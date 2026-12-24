//! The prover's message and its summary.
use super::*;

/// The digest after a part, which it reads unless a test leaves that out.
pub(super) fn step_on(before: &Digest, part: &[u8], reads: bool) -> Digest {
    if reads { step(before, part) } else { step(before, &[]) }
}

/// The parts of a message and the coins after each.
pub(super) struct Chain {
    pub(super) all: Vec<Vec<Data>>,
    pub(super) drawn: Vec<Stream>,
}

/// Reads the parts, and appends the digest after each.
pub(super) fn chain(
    parts: &[[usize; 1 + COUNT]],
    message: &[u8],
    (mut h, without): (Digest, u64),
    out: &mut Vec<u8>,
) -> Result<Chain, Abort> {
    let (mut all, mut drawn, mut at) = (Vec::new(), Vec::new(), 0);
    for l in 0..parts.len() {
        let len = bytes(&parts[l]);
        all.push(take(&parts[l], &message[at..at + len])?);
        h = step_on(&h, &message[at..at + len], l + 1 < parts.len() || !rule::off(without, THETA));
        out.extend_from_slice(&h);
        drawn.push(coins(&h));
        at += len;
    }
    Ok(Chain { all, drawn })
}

/// Folds a ring if it has this level. False at a node.
pub(super) fn fold_one(piles: &mut Piles, has: bool, ring: usize, kept: &Data, drawn: &mut Stream) -> bool {
    !has || piles.fold(ring, kept, drawn)
}

/// Folds all rings that have level l, on one vector for each ring. Test if a coin is a node.
pub(super) fn fold(
    shape: &Shape,
    l: usize,
    piles: &mut Piles,
    values: &[Data],
    drawn: &mut Stream,
) -> Result<(), Abort> {
    for i in 0..COUNT {
        if !fold_one(piles, shape.has(i, l), i, &values[i], drawn) {
            return Err(Abort::Test);
        }
    }
    Ok(())
}

pub(super) fn fold_all(shape: &Shape, piles: &mut Piles, chain: &mut Chain) -> Result<(), Abort> {
    for l in 0..shape.levels {
        fold(shape, l, piles, &chain.all[1 + l][1..], &mut chain.drawn[1 + l])?;
    }
    Ok(())
}

/// Appends x and the public term of Delta for each ring with rows.
pub(super) fn put_ends(shape: &Shape, piles: &Piles, last: &[Data], drawn: &mut Stream, out: &mut Vec<u8>) {
    for k in 0..shape.rings.len() {
        let i = shape.rings[k];
        put(out, RINGS[i], &last[1 + i]);
        put(out, RINGS[i], &piles.delta(i, &last[1 + i], true, drawn));
    }
}

/// The tail with no signature, from a shadow and the parts of a message. Test if a coin is a node.
pub(super) fn tail_of(
    kid: &Digest,
    case: &[u8],
    mut shadow: Sheet,
    shape: &Shape,
    message: &[u8],
) -> Result<Vec<u8>, Abort> {
    let (st, parts) = (statement(kid, case, &shadow), shape.parts());
    let (mut out, last) = (Vec::with_capacity(shape.tail()), shape.levels + 1);
    out.extend_from_slice(&shape.head(shadow.j));
    out.extend_from_slice(&shadow.form());
    out.extend_from_slice(&st);
    let mut chain = chain(&parts, message, (st, shadow.without), &mut out)?;
    shadow.book.enter(&chain.all[0]);
    let mut piles = shadow.book.weigh(&mut chain.drawn[0], &noughts(), shadow.without);
    fold_all(shape, &mut piles, &mut chain)?;
    put_ends(shape, &piles, &chain.all[last], &mut chain.drawn[last], &mut out);
    Ok(out)
}

/// Steps 1 to 3 at the prover. case is the signing layer's description, with kind and name. Test if a row is not zero.
pub fn prove(
    signer: &mut Signer,
    keys: &Keys,
    kid: &Digest,
    case: &[u8],
    own: Sheet,
    shadow: Sheet,
) -> Result<Vec<u8>, Abort> {
    ct::wiped!(STACK, { proved(signer, keys, kid, case, own, shadow) })
}

/// Appends the inputs less their masks.
pub(super) fn put_inputs(inner: &[Data], masks: &[Data], out: &mut Vec<u8>) {
    for i in 0..1 + COUNT {
        put(out, INPUTS[i], &minus(INPUTS[i], &inner[i], &masks[i]));
    }
}

/// The values of level l in one ring, or nothing. It appends them less their masks.
pub(super) fn level_in(
    shape: &Shape,
    piles: &Piles,
    masks: &[Data],
    (i, l): (usize, usize),
    out: &mut Vec<u8>,
) -> Data {
    if !shape.has(i, l) {
        return Data::None;
    }
    let values = piles.values(i, shape.blocks[i][l]);
    put(out, RINGS[i], &minus(RINGS[i], &values, &shape.kept(masks, i, l)));
    values
}

pub(super) fn level_values(
    shape: &Shape,
    piles: &Piles,
    masks: &[Data],
    l: usize,
    out: &mut Vec<u8>,
) -> Vec<Data> {
    let mut values = Vec::with_capacity(COUNT);
    for i in 0..COUNT {
        values.push(level_in(shape, piles, masks, (i, l), out));
    }
    values
}

/// Sends level l and folds. It gives the next digest.
pub(super) fn level(
    shape: &Shape,
    piles: &mut Piles,
    masks: &[Data],
    (l, h): (usize, &Digest),
    out: &mut Vec<u8>,
) -> Result<Digest, Abort> {
    let from = out.len();
    let values = level_values(shape, piles, masks, l, out);
    ct::open_slice(&out[from..]);
    let h = step(h, &out[from..]);
    fold(shape, l, piles, &values, &mut coins(&h))?;
    Ok(h)
}

pub(super) fn levels(
    shape: &Shape,
    piles: &mut Piles,
    masks: &[Data],
    mut h: Digest,
    out: &mut Vec<u8>,
) -> Result<Digest, Abort> {
    for l in 0..shape.levels {
        h = level(shape, piles, masks, (l, &h), out)?;
    }
    Ok(h)
}

/// Appends X of each ring with products.
pub(super) fn put_lefts(shape: &Shape, piles: &Piles, out: &mut Vec<u8>) {
    for i in 0..COUNT {
        if shape.has(i, 0) {
            put(out, RINGS[i], &piles.left(i));
        }
    }
}

/// Whether these are a holder's sheet on itself and a shadow's of the same form.
pub(super) fn matched(keys: &Keys, own: &Sheet, shadow: &Sheet) -> bool {
    let good = own.fits(Some(keys)) && own.j == keys.me && shadow.j == own.j && shadow.owner.is_none();
    good && own.book.like(&shadow.book) && own.named == shadow.named
}

pub(super) fn proved(
    signer: &mut Signer,
    keys: &Keys,
    kid: &Digest,
    case: &[u8],
    mut own: Sheet,
    shadow: Sheet,
) -> Result<Vec<u8>, Abort> {
    let shape = Shape::of(&own.book)?;
    if !matched(keys, &own, &shadow) || case.len() > MOST_BYTES {
        return Err(Abort::Order);
    }
    let st = statement(kid, case, &shadow);
    let room = all_bytes(&shape.parts(), SIGNATURE_BYTES);
    let (masks, mut out) = (shape.masks(keys, own.j, &st), Vec::with_capacity(room));
    own.book.add(&shadow.book);
    #[allow(unused_mut)]
    let mut inner = own.book.inner();
    #[cfg(feature = "lab")]
    lab::bend(&mut inner, own.lie);
    put_inputs(&inner, &masks, &mut out);
    own.book.enter(&inner);
    if !own.book.holds() && !rule::off(own.without, TRUE_ROWS) {
        out.zeroize();
        return Err(Abort::Test);
    }
    ct::open_slice(&out);
    let (h, last) = (step(&st, &out), lasts(&shape, &masks));
    let mut piles = own.book.weigh(&mut coins(&h), &last, own.without);
    let _h = levels(&shape, &mut piles, &masks, h, &mut out)?;
    let from = out.len();
    put_lefts(&shape, &piles, &mut out);
    ct::open_slice(&out[from..]);
    #[cfg(feature = "lab")]
    lab::fit(&mut out, from, &_h, &shape, &piles, own.lie);
    let sm = summary(kid, case, &tail_of(kid, case, shadow, &shape, &out)?);
    out.extend_from_slice(&signer.sign(kid, Tag::Summary, &sm, &[]));
    Ok(out)
}

/// What the coordinator holds of an account.
pub struct Account {
    /// The prover.
    pub j: usize,
    /// The rings, one value for each.
    pub rings: Vec<Ring>,
    /// sm.
    pub summary: Digest,
    /// The part of the summary after the case, and the signature. Holders take it with the case.
    pub tail: Vec<u8>,
}

/// The summary from the prover's message. It names the sender of a malformed message, and counts it late if its
/// signature fails or a coin is a node. Order on a holder's sheet and on a case past MOST_BYTES.
pub fn summarize(
    roster: &Roster,
    kid: &Digest,
    case: &[u8],
    shadow: Sheet,
    message: &[u8],
) -> Result<Account, Fault> {
    let (Ok(shape), j) = (Shape::of(&shadow.book), shadow.j) else { return Err(Fault::Order) };
    if !shadow.fits(None) || case.len() > MOST_BYTES {
        return Err(Fault::Order);
    }
    let len = all_bytes(&shape.parts(), 0);
    if message.len() != len + SIGNATURE_BYTES {
        return Err(Fault::Named(1 << j));
    }
    let mut tail = match tail_of(kid, case, shadow, &shape, message) {
        Ok(tail) => tail,
        Err(Abort::Malformed) => return Err(Fault::Named(1 << j)),
        Err(_) => return Err(Fault::Late(1 << j)),
    };
    let sm = summary(kid, case, &tail);
    if !roster.holds(Tag::Summary, j, &sm, &[], &message[len..]) {
        return Err(Fault::Late(1 << j));
    }
    tail.extend_from_slice(&message[len..]);
    Ok(Account { j, rings: shape.rings(), summary: sm, tail })
}

/// The prover that a tail names, and sm, if its signature holds. A holder calls it before it builds a sheet.
pub fn signed(roster: &Roster, kid: &Digest, case: &[u8], tail: &[u8]) -> Result<(usize, Digest), Abort> {
    if tail.len() < HEAD + SIGNATURE_BYTES || case.len() > MOST_BYTES {
        return Err(Abort::Malformed);
    }
    let (j, end) = (tail[0] as usize, tail.len() - SIGNATURE_BYTES);
    let sm = summary(kid, case, &tail[..end]);
    if roster.holds(Tag::Summary, j, &sm, &[], &tail[end..]) { Ok((j, sm)) } else { Err(Abort::Test) }
}

/// The rings that a tail names.
pub fn rings(tail: &[u8]) -> Result<Vec<Ring>, Abort> {
    if tail.len() < HEAD || tail[2] == 0 || tail[2] >> COUNT != 0 {
        return Err(Abort::Malformed);
    }
    Ok(marked(tail[2]))
}
