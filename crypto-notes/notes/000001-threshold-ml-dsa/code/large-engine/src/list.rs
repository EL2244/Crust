//! Lists of bare points. The coordinator hands out the points of the first holders, and each party computes the others.
use crate::Abort;
use crate::base;
use crate::base::Data;
use crate::base::Held;
use crate::base::Planes;
use crate::base::Ring;
use crate::hash;
use crate::hash::Digest;
use crate::hash::Key;
use crate::keys::Keys;
use crate::points;
use crate::points::Terms;
use crate::rule;

/// Bytes of stack that a call overwrites when it ends, as a best effort.
const STACK: usize = 1 << 13;

/// A vector of wires in a list.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Part {
    /// Its ring.
    pub ring: Ring,
    /// Its lanes.
    pub count: usize,
    /// Its degree, under M - f.
    pub degree: usize,
}

impl Part {
    fn bytes(&self) -> usize {
        Ring::bytes(self.ring.planes(), self.count, self.ring.bits())
    }
}

/// Bytes of the points of one holder, and of those that are handed out.
fn sizes(parts: &[Part]) -> (usize, usize) {
    let mut out = (0, 0);
    for i in 0..parts.len() {
        out = (out.0 + parts[i].bytes(), out.1 + (parts[i].degree + 1) * parts[i].bytes());
    }
    out
}

/// Bytes of a message and of a reply.
pub fn bytes(terms: &Terms, parts: &[Part]) -> (usize, usize) {
    (sizes(parts).0 + 32 * (terms.n - 1), sizes(parts).1 + 32)
}

/// The digest of a holder's points.
fn named(points: &[u8]) -> Digest {
    hash::digest("large-engine/points", &[points])
}

/// The MAC from one holder toward another, on the digest of the sender's points.
fn mac(keys: &Keys, view: &Digest, (from, to): (usize, usize), points: &Digest, without: u64) -> Key {
    let ends = if rule::off(without, rule::LIST_ENDS) { [0, 0] } else { keys.terms.ends(from, to) };
    hash::short(&keys.pairs[from + to - keys.me], "large-engine/list", &[view, &ends, points])
}

/// Appends the bytes of points.
pub fn put(x: &Data, out: &mut Vec<u8>) {
    match x {
        Data::Bit(x) => x.encode(out, 1),
        Data::Small(x) => x.encode(out, 17),
        Data::Wide(x) => x.encode(out, 64),
        Data::Q(x) => x.encode(out, 23),
        Data::Huge(x) => x.encode(out, 104),
        Data::None => {}
    }
}

/// The bytes of the own points, which the list shows. Each part is marked as public before the string grows.
fn shown(own: &[Data]) -> Vec<u8> {
    let mut out = Vec::new();
    for i in 0..own.len() {
        let mut part = Vec::with_capacity(room(&own[i]));
        put(&own[i], &mut part);
        ct::open_slice(&part);
        out.extend_from_slice(&part);
    }
    out
}

/// A bound on the bytes of points.
fn room(x: &Data) -> usize {
    match x {
        Data::Bit(x) => 8 * x.data.len(),
        Data::Small(x) => 4 * x.data.len(),
        Data::Wide(x) => 8 * x.data.len(),
        Data::Q(x) => 4 * x.data.len(),
        Data::Huge(x) => 16 * x.data.len(),
        Data::None => 0,
    }
}

/// The message: the own points of all parts, and one MAC toward each other holder. The digest names the list.
pub fn send(keys: &Keys, view: &Digest, own: &[Data], without: u64) -> Vec<u8> {
    ct::wiped!(STACK, {
        let mut out = shown(own);
        let points = named(&out);
        for v in 0..keys.terms.n {
            if v != keys.me {
                out.extend_from_slice(&ct::open(mac(keys, view, (keys.me, v), &points, without)));
            }
        }
        out
    })
}

/// From the points that are handed out to the values in all slots, with the bytes of each holder's points appended.
fn extend<B: Held>(terms: &Terms, part: &Part, given: &[u8], all: &mut [Vec<u8>]) -> Result<Data, Abort> {
    let (w, n, bits) = (part.ring.planes(), part.degree + 1, part.ring.bits());
    let known = Planes::<B>::decode(given, n * w, part.count, bits)?;
    let (mut nodes, mut at) = (Vec::with_capacity(n), Vec::with_capacity(terms.n + terms.slots));
    for j in 0..terms.n {
        if j < n { nodes.push(terms.point::<B>(j)) } else { at.push(terms.point::<B>(j)) }
    }
    for s in 0..terms.slots {
        at.push(terms.slot::<B>(s));
    }
    let rest = points::map::<B>(&nodes, &at).times(&known);
    for j in 0..terms.n {
        for c in 0..w {
            let plane = if j < n { known.plane(j * w + c) } else { rest.plane((j - n) * w + c) };
            B::encode(&mut all[j], plane, part.count, bits);
        }
    }
    let mut out = Planes::<B>::new(terms.slots * w, part.count);
    out.data.copy_from_slice(&rest.data[(terms.n - n) * w * rest.words()..]);
    Ok(B::hold(out))
}

/// The same for the part whose points start at byte at. Order for a degree that is too high.
fn one(terms: &Terms, part: &Part, given: &[u8], at: usize, all: &mut [Vec<u8>]) -> Result<Data, Abort> {
    let len = (part.degree + 1) * part.bytes();
    if part.degree + terms.f >= terms.n {
        return Err(Abort::Order);
    }
    match part.ring {
        Ring::Bit => extend::<base::Bit>(terms, part, &given[at..at + len], all),
        Ring::Small => extend::<base::Small>(terms, part, &given[at..at + len], all),
        Ring::Wide => extend::<base::Wide>(terms, part, &given[at..at + len], all),
        Ring::Q => extend::<base::Q>(terms, part, &given[at..at + len], all),
        Ring::Huge => extend::<base::Huge>(terms, part, &given[at..at + len], all),
    }
}

/// The slots of all parts and the points of all holders, from the points that are handed out.
fn open(terms: &Terms, parts: &[Part], given: &[u8]) -> Result<(Vec<Data>, Vec<Vec<u8>>), Abort> {
    let (mut out, mut all, mut at) = (Vec::with_capacity(parts.len()), vec![Vec::new(); terms.n], 0);
    let mut fault = None;
    for i in 0..parts.len() {
        if fault.is_none() {
            match one(terms, &parts[i], given, at, &mut all) {
                Ok(slots) => out.push(slots),
                Err(why) => fault = Some(why),
            }
            at += (parts[i].degree + 1) * parts[i].bytes();
        }
    }
    if let Some(why) = fault { Err(why) } else { Ok((out, all)) }
}

/// The replies, and the slots that the points of the first holders give. Order unless the terms are valid.
pub fn relay(
    terms: &Terms,
    parts: &[Part],
    messages: &[Vec<u8>],
) -> Result<(Vec<Vec<u8>>, Vec<Data>), Abort> {
    if !terms.valid() {
        return Err(Abort::Order);
    }
    let (n, each, mut good) = (terms.n, sizes(parts).0, messages.len() == terms.n);
    for j in 0..messages.len() {
        good &= messages[j].len() == bytes(terms, parts).0;
    }
    if !good {
        return Err(Abort::Malformed);
    }
    let (mut given, mut at) = (Vec::with_capacity(sizes(parts).1 + 32), 0);
    for i in 0..parts.len() {
        for j in 0..n.min(parts[i].degree + 1) {
            given.extend_from_slice(&messages[j][at..at + parts[i].bytes()]);
        }
        at += parts[i].bytes();
    }
    let (slots, mut out) = (open(terms, parts, &given)?.0, Vec::with_capacity(n));
    for v in 0..n {
        let mut sum = [0u8; 32];
        for j in 0..n {
            for k in 0..if j == v { 0 } else { 32 } {
                sum[k] ^= messages[j][each + 32 * (v - (v > j) as usize) + k];
            }
        }
        out.push([&given[..], &sum].concat());
    }
    Ok((out, slots))
}

/// The slots of each part, as kappa points after each other. Test unless the own points stand and the MACs hold.
pub fn take(
    keys: &Keys,
    view: &Digest,
    (parts, own): (&[Part], &[Data]),
    reply: &[u8],
    without: u64,
) -> Result<Vec<Data>, Abort> {
    ct::wiped!(STACK, { test(keys, view, (parts, own), reply, without) })
}

fn test(
    keys: &Keys,
    view: &Digest,
    (parts, own): (&[Part], &[Data]),
    reply: &[u8],
    without: u64,
) -> Result<Vec<Data>, Abort> {
    let (terms, mine, mut sum) = (&keys.terms, shown(own), [0u8; 32]);
    if reply.len() != bytes(terms, parts).1 {
        return Err(Abort::Malformed);
    }
    let (slots, all) = open(terms, parts, &reply[..reply.len() - 32])?;
    for j in 0..terms.n {
        if j != keys.me {
            let each = mac(keys, view, (j, keys.me), &named(&all[j]), without);
            for k in 0..32 {
                sum[k] ^= each[k];
            }
        }
    }
    let stands = hash::same(&mine, &all[keys.me]) || rule::off(without, rule::LIST_OWN);
    let holds = hash::same(&sum, &reply[reply.len() - 32..]) || rule::off(without, rule::LIST_MACS);
    if stands && holds { Ok(slots) } else { Err(Abort::Test) }
}
