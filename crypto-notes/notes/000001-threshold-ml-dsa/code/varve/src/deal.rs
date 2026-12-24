//! Verifiable secret sharing on a log. A dealer sends each member a capsule, whose key gives a stream. The
//! streams of the members that follow the dealer are their points, and every other member gets its point less
//! its stream. One random sum of all polynomials, hidden by blinding polynomials, shows the degree.
use crate::ext::{self, Secret};
use crate::field::{self, hankel};
use crate::hash;
use crate::setup::place;
use crate::source::Source;
use crate::wire::{CAPSULE, Digest};
use zeroize::{Zeroize, Zeroizing};

/// The rows of the check on degrees.
pub const ROWS: usize = 36;

/// A vector of polynomials of one form.
#[derive(Clone, Copy)]
pub struct Sharing {
    /// The degree, below the number of members.
    pub degree: usize,
    /// The number of polynomials, without the blinding ones.
    pub len: usize,
    /// Whether all have the value 0 at 0.
    pub zero: bool,
}

/// What all parties know of one dealing before it starts.
pub struct Frame {
    /// The run.
    pub run: Digest,
    /// The number of parties.
    pub n: usize,
    /// The members, rising.
    pub members: Vec<u16>,
    /// Their keys for this run.
    pub keys: Vec<Vec<u8>>,
    /// The vectors that each dealer shares.
    pub sharings: Vec<Sharing>,
}

/// A party's points of one dealing: one vector for each sharing.
pub type Shares = Vec<Zeroizing<Vec<u16>>>;

/// A dealer's post and its own points.
pub struct Dealt {
    /// The body: the random sums.
    pub body: Vec<u8>,
    /// The parts.
    pub parts: Vec<Vec<u8>>,
    /// The dealer's points.
    pub own: Shares,
}

/// The points that fix a dealer's polynomials: 0, then the members that follow it in cyclic order.
fn nodes(members: &[u16], dealer_at: usize, degree: usize) -> Vec<u16> {
    let mut out = vec![0];
    for k in 1..degree + 1 {
        out.push(members[(dealer_at + k) % members.len()]);
    }
    out
}

/// The values at x of the polynomials through the rows. A sharing of zero has no row for the point 0.
fn carry(s: Sharing, nodes: &[u16], rows: &[Vec<u16>], len: usize, x: u16) -> Vec<u16> {
    let w = field::weights(nodes, x);
    let skip = if s.zero { 1 } else { 0 };
    field::combine(&w[skip..], rows, &field::first(rows.len()), 0, len)
}

fn stream(run: &Digest, kind: usize, dealer: u16, to: u16, key: &[u8; 32], len: usize) -> Vec<u16> {
    hash::stream(run, kind as u8, dealer as u8, to as u8, key, len + ROWS)
}

/// The public weights of the check, which follow from all parts.
fn weigh(run: &Digest, kind: usize, dealer: u16, parts: &[Digest], len: usize) -> Vec<u16> {
    hash::weigh(run, kind as u8, dealer as u8, parts, len + ROWS - 1)
}

/// The random sum at one point: the blinding values plus the Hankel matrix times the others.
fn sum(g: &[u16], point: &[u16], len: usize) -> [u16; ROWS] {
    let mut out = hankel::<ROWS>(g, &point[..len]);
    field::add_assign(&mut out, &point[len..]);
    out
}

/// The coins of a dealer's capsule to one member.
pub fn coins(seed: &Source, to: u16) -> Zeroizing<[u8; 32]> {
    seed.key(1, to)
}

/// Appends the random sums at all nodes.
fn sums_at(g: &[u16], rows: &[Vec<u16>], len: usize, out: &mut Vec<u16>) {
    for k in 0..rows.len() {
        out.extend_from_slice(&sum(g, &rows[k], len));
    }
}

fn digests_of(parts: &[Vec<u8>]) -> Vec<Digest> {
    let mut out = Vec::new();
    for j in 0..parts.len() {
        out.push(crate::log::part_digest(&parts[j]));
    }
    out
}

/// Overwrites and empties each row.
pub fn wipe(rows: &mut [Vec<u16>]) {
    for i in 0..rows.len() {
        rows[i].zeroize();
    }
}

impl Frame {
    /// The values at the nodes of one sharing. constants holds the values at 0, and the blinding ones are drawn.
    fn rows(
        &self,
        kind: usize,
        me: u16,
        at: &[u16],
        keys: &[Secret],
        constants: &[u16],
        seed: &Source,
    ) -> Vec<Vec<u16>> {
        let s = self.sharings[kind];
        let mut rows = Vec::new();
        if !s.zero {
            let mut row = Vec::with_capacity(constants.len() + ROWS);
            row.extend_from_slice(constants);
            let blinds = seed.values(2, kind as u16, ROWS);
            row.extend_from_slice(&blinds);
            rows.push(row);
        }
        for k in 1..at.len() {
            rows.push(stream(&self.run, kind, me, at[k], &keys[at[k] as usize - 1], s.len));
        }
        rows
    }

    /// Adds each other member's point less its stream to its part, and gives the dealer's own point.
    fn hand_out(
        &self,
        kind: usize,
        me: u16,
        at: &[u16],
        rows: &[Vec<u16>],
        keys: &[Secret],
        parts: &mut [Vec<u8>],
    ) -> Vec<u16> {
        let s = self.sharings[kind];
        for m in 0..self.members.len() {
            let j = self.members[m];
            if j != me && place(at, j).is_none() {
                let mut point = carry(s, at, rows, s.len + ROWS, j);
                let pad = Zeroizing::new(stream(&self.run, kind, me, j, &keys[j as usize - 1], s.len));
                field::sub_assign(&mut point, &pad);
                field::pack(&point, &mut parts[j as usize - 1]);
            }
        }
        let mut own = carry(s, at, rows, s.len + ROWS, me);
        own[s.len..].zeroize();
        own.truncate(s.len);
        own
    }

    /// The capsule to party j and its key. A party that is no member, and the dealer, get none.
    fn capsule(&self, me: u16, j: u16, seed: &Source) -> Option<(Vec<u8>, Secret)> {
        if j != me {
            if let Some(m) = place(&self.members, j) {
                return ext::encapsulate(&self.keys[m], &coins(seed, j));
            }
        }
        Some((Vec::new(), Zeroizing::new([0; 32])))
    }

    fn capsules(&self, me: u16, seed: &Source) -> Option<(Vec<Vec<u8>>, Vec<Secret>)> {
        let (mut parts, mut keys) = (Vec::new(), Vec::with_capacity(self.n));
        for j in 1..self.n as u16 + 1 {
            let (capsule, key) = self.capsule(me, j, seed)?;
            parts.push(capsule);
            keys.push(key);
        }
        Some((parts, keys))
    }

    /// Deals. constants has one vector for each sharing, empty for a sharing of zero. None if me is no member.
    pub fn deal(&self, me: u16, constants: &[Zeroizing<Vec<u16>>], seed: &Source) -> Option<Dealt> {
        let me_at = place(&self.members, me)?;
        let (mut parts, keys) = self.capsules(me, seed)?;
        let (mut all_rows, mut own) = (Vec::new(), Vec::new());
        for kind in 0..self.sharings.len() {
            let at = nodes(&self.members, me_at, self.sharings[kind].degree);
            let rows = self.rows(kind, me, &at, &keys, &constants[kind], seed);
            own.push(Zeroizing::new(self.hand_out(kind, me, &at, &rows, &keys, &mut parts)));
            all_rows.push(rows);
        }
        let digests = digests_of(&parts);
        let mut sums = Vec::new();
        for kind in 0..self.sharings.len() {
            let len = self.sharings[kind].len;
            sums_at(&weigh(&self.run, kind, me, &digests, len), &all_rows[kind], len, &mut sums);
            wipe(&mut all_rows[kind]);
        }
        Some(Dealt { body: crate::open::packed(&sums), parts, own })
    }

    fn node_rows(&self, kind: usize) -> usize {
        let s = self.sharings[kind];
        if s.zero { s.degree } else { s.degree + 1 }
    }

    /// The random sums of a body at the nodes, one row for each node of each sharing, if the body is well formed.
    pub fn sums(&self, body: &[u8]) -> Option<Vec<Vec<u16>>> {
        let mut count = 0;
        for kind in 0..self.sharings.len() {
            count += self.node_rows(kind);
        }
        let values = field::unpack(body, count * ROWS)?;
        let mut rows = Vec::new();
        for k in 0..count {
            rows.push(values[k * ROWS..(k + 1) * ROWS].to_vec());
        }
        Some(rows)
    }

    /// The point of member j in one sharing, with the number of bytes of rest that it used, if it passes the check.
    fn point(
        &self,
        kind: usize,
        dealer: u16,
        j: u16,
        at: &[u16],
        digests: &[Digest],
        sums: &[Vec<u16>],
        key: &[u8; 32],
        rest: &[u8],
    ) -> Option<(Zeroizing<Vec<u16>>, usize)> {
        let s = self.sharings[kind];
        let mut point = Zeroizing::new(stream(&self.run, kind, dealer, j, key, s.len));
        let mut used = 0;
        if place(at, j).is_none() {
            used = field::packed_len(s.len + ROWS);
            if rest.len() < used {
                return None;
            }
            field::add_assign(&mut point, &field::unpack(&rest[..used], s.len + ROWS)?);
        }
        let found = sum(&weigh(&self.run, kind, dealer, digests, s.len), &point, s.len);
        let passes = ct::open(field::equal(&found, &carry(s, at, sums, ROWS, j)));
        point[s.len..].zeroize();
        point.truncate(s.len);
        if passes { Some((point, used)) } else { None }
    }

    /// The points of member j, from the key of its capsule and the rest of its part, if all pass the check.
    fn points(
        &self,
        dealer: u16,
        j: u16,
        digests: &[Digest],
        sums: &[Vec<u16>],
        key: &[u8; 32],
        rest: &[u8],
    ) -> Option<Shares> {
        let dealer_at = place(&self.members, dealer)?;
        let (mut shares, mut used, mut row) = (Vec::new(), 0, 0);
        for kind in 0..self.sharings.len() {
            let at = nodes(&self.members, dealer_at, self.sharings[kind].degree);
            let next = row + self.node_rows(kind);
            let (point, bytes) =
                self.point(kind, dealer, j, &at, digests, &sums[row..next], key, &rest[used..])?;
            shares.push(point);
            used += bytes;
            row = next;
        }
        if used == rest.len() { Some(shares) } else { None }
    }

    /// Member j's check of its part, under its decapsulation key for this run.
    pub fn receive(
        &self,
        dealer: u16,
        j: u16,
        digests: &[Digest],
        sums: &[Vec<u16>],
        dk: &[u8],
        part: &[u8],
    ) -> Option<Shares> {
        if part.len() < CAPSULE {
            return None;
        }
        let key = ext::decapsulate(dk, &part[..CAPSULE])?;
        self.points(dealer, j, digests, sums, &key, &part[CAPSULE..])
    }

    /// Anyone's check of a dealer's answer to a complaint of j: the coins of the capsule and the rest of the part.
    pub fn reopen(
        &self,
        dealer: u16,
        j: u16,
        digests: &[Digest],
        sums: &[Vec<u16>],
        m: &[u8; 32],
        rest: &[u8],
    ) -> Option<Shares> {
        let (mut part, key) = ext::encapsulate(&self.keys[place(&self.members, j)?], m)?;
        part.extend_from_slice(rest);
        if crate::log::part_digest(&part) != digests[j as usize - 1] {
            return None;
        }
        self.points(dealer, j, digests, sums, &key, rest)
    }
}
