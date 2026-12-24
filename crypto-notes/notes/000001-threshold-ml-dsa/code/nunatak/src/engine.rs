//! A batch of preprocessing, with the first signer E1 as the coordinator.
//!
//! Round 0: E1 sends the plan and its fresh nonce n1 to E2, which answers with its n2 and its tag on the request.
//! Round 1: E1 sends the request with both signers' tags to the dealer D, which answers with one part for each
//! signer, padded and MACed under the seed that it shares with that signer, and keeps nothing. Then E1 and E2 alternate messages under pads of seed C, each drawn
//! under a name that hashes all earlier messages, so that a signer that has seen another message pads with another
//! stream. A message carries all that its sender can send at that point: its halves of the next openings of the
//! adder (the nonce side of the fresh nonces and then the commitment side of all attempts, one opening after
//! another), a coin of the other signer's proof with its tag, a level of its own proof, and in its last message a
//! MAC over all messages. Each message ends with its own MAC over all earlier messages and itself, which the other
//! signer checks before it reads anything of the message. In their first two messages the signers also finish the dealer's proof: they compare its last coin
//! and swap their final values.
//!
//! Each item of a side (a fresh nonce, or an attempt) is expanded from the pair keys under its number; the
//! coordinates of all items of a side are bitsliced together, item after item.
use crate::adder::{self, Dealt, Draw, Evaluator, Part, Planes, Proof, Shares, Side};
use crate::field::{Field, Gf256};
use crate::hash::{self, Key, Sid, stream};
use crate::params::{COMMIT_LEN, LANES, LEVELS, NONCE_LEN};
use crate::pieces::{self, AttemptPiece, NoncePiece};
use crate::proof::{self, Coin, Shape};
use crate::{Abort, Roles, tags};
use mldsa::{Matrix, Stream};
use zeroize::{Zeroize, Zeroizing};

#[cfg(feature = "cheat")]
mod cheat;
#[cfg(feature = "cheat")]
pub use cheat::{Lie, SignerLie, dealer_lying};

/// The most fresh nonces, old nonces or attempts of one batch.
pub const MOST: usize = 64;
/// Words of a plane for one nonce (1280 coordinates) and for one attempt's commitment (1536).
const NONCE_WORDS: usize = NONCE_LEN / 64;
const COMMIT_WORDS: usize = COMMIT_LEN / 64;
/// Bytes of a field element of the check.
const FIELD: usize = 32;
/// Bytes of the dealer's tags on one attempt: on eta, then the nonce tag and the commitment tag.
const ATTEMPT_TAGS: usize = tags::FIELD_BYTES + 2 * tags::TAG_BYTES;

/// Plain bytes that hold secrets, wiped on drop.
type Plain = Zeroizing<Vec<u8>>;
/// Tags on coins, wiped on drop.
type CoinTags = Zeroizing<Vec<Gf256>>;

/// An unspent nonce of an earlier batch under the same roles: that batch's name and the nonce's number there.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OldNonce {
    /// The earlier batch.
    pub sid: Sid,
    /// The nonce's number in it.
    pub number: u32,
}

/// What a batch prepares: the roles, the number of fresh nonces, the old nonces that it names again, and for each
/// attempt the place of its nonce in the list of fresh nonces followed by old ones.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Plan {
    /// The roles.
    pub roles: Roles,
    /// Fresh nonces, numbered from 0 in this batch.
    pub fresh: usize,
    /// Old nonces.
    pub old: Vec<OldNonce>,
    /// The nonce of each attempt.
    pub attempts: Vec<usize>,
}

impl Plan {
    /// The plan as bytes: roles, fresh, old count, each old nonce (sid and number), attempts, each attempt's nonce.
    /// Counts and places are cut to a byte, which holds them in each plan that passes valid.
    pub fn encode(&self) -> Vec<u8> {
        let mut out = vec![self.roles.byte(), self.fresh as u8, self.old.len() as u8];
        for i in 0..self.old.len() {
            out.extend_from_slice(&self.old[i].sid);
            out.extend_from_slice(&self.old[i].number.to_le_bytes());
        }
        out.push(self.attempts.len() as u8);
        for i in 0..self.attempts.len() {
            out.push(self.attempts[i] as u8);
        }
        out
    }

    /// Reads a plan and gives it with the place after it, or None if it is malformed: counts above MOST, no
    /// attempt, a nonce that no attempt uses, or an attempt's nonce out of range.
    pub fn decode(bytes: &[u8], at: usize) -> Option<(Plan, usize)> {
        let roles = Roles::from_byte(*bytes.get(at)?)?;
        let (fresh, olds) = (*bytes.get(at + 1)? as usize, *bytes.get(at + 2)? as usize);
        let first = at + 3;
        if bytes.len() < first + 68 * olds + 1 {
            return None;
        }
        let old = old_nonces(bytes, first, olds);
        let place = first + 68 * olds;
        let count = bytes[place] as usize;
        if bytes.len() < place + 1 + count {
            return None;
        }
        let attempts = nonce_places(bytes, place + 1, count);
        let plan = Plan { roles, fresh, old, attempts };
        if plan.valid() { Some((plan, place + 1 + count)) } else { None }
    }

    /// Whether a party accepts the plan: roles that are a permutation of the three parties, at most MOST fresh
    /// nonces, old nonces and attempts, at least one attempt, each attempt's nonce in range, and each nonce named by
    /// an attempt.
    pub fn valid(&self) -> bool {
        // The bounds come before the sum, which then cannot overflow.
        if !self.roles.valid()
            || self.fresh > MOST
            || self.old.len() > MOST
            || self.attempts.is_empty()
            || self.attempts.len() > MOST
        {
            return false;
        }
        let nonces = self.fresh + self.old.len();
        // An old nonce's number is its place in its own batch, below MOST, and a plan names each old nonce once.
        let mut numbers_ok = true;
        for o in 0..self.old.len() {
            numbers_ok &= (self.old[o].number as usize) < MOST;
            for p in 0..o {
                numbers_ok &=
                    !(self.old[p].number == self.old[o].number && equal(&self.old[p].sid, &self.old[o].sid));
            }
        }
        if !numbers_ok {
            return false;
        }
        let mut used = vec![false; nonces];
        let mut all = true;
        for a in 0..self.attempts.len() {
            if self.attempts[a] < nonces {
                used[self.attempts[a]] = true;
            } else {
                all = false;
            }
        }
        for i in 0..nonces {
            all &= used[i];
        }
        all
    }
}

/// The count old nonces named from place first, 68 bytes each.
fn old_nonces(bytes: &[u8], first: usize, count: usize) -> Vec<OldNonce> {
    let mut old = Vec::new();
    for i in 0..count {
        old.push(old_nonce(bytes, first + 68 * i));
    }
    old
}

/// The count places of attempts' nonces from place first, a byte each.
fn nonce_places(bytes: &[u8], first: usize, count: usize) -> Vec<usize> {
    let mut places = Vec::new();
    for i in 0..count {
        places.push(bytes[first + i] as usize);
    }
    places
}

/// The old nonce named by the 68 bytes from place at: its batch's sid, then its number.
fn old_nonce(bytes: &[u8], at: usize) -> OldNonce {
    let mut sid = [0u8; 64];
    sid.copy_from_slice(&bytes[at..at + 64]);
    let n = at + 64;
    OldNonce { sid, number: u32::from_le_bytes([bytes[n], bytes[n + 1], bytes[n + 2], bytes[n + 3]]) }
}

/// The request to the dealer: the key's hash tr, the plan, and both signers' fresh nonces.
pub fn request(tr: &[u8; 64], plan: &Plan, n1: &[u8; 32], n2: &[u8; 32]) -> Vec<u8> {
    let mut out = b"nunatak/request".to_vec();
    out.extend_from_slice(tr);
    out.extend_from_slice(&plan.encode());
    out.extend_from_slice(n1);
    out.extend_from_slice(n2);
    out
}

/// Bytes of a signer's tag on a request.
pub const REQUEST_TAG: usize = 32;

/// A signer's tag on the request of name sid, under the pair key that it shares with the dealer (of piece A for E1,
/// B for E2). E1 sends the dealer the request, its own tag and E2's, so that the dealer works for the two alone.
pub fn request_tag(key: &Key, sid: &Sid, first: bool) -> [u8; REQUEST_TAG] {
    let mut tag = [0u8; REQUEST_TAG];
    stream(key, sid, &label("request", first), 0).squeeze(&mut tag);
    tag
}

/// The plan and the two nonces of a request under this key's tr, or None.
pub fn read_request(tr: &[u8; 64], rq: &[u8]) -> Option<(Plan, [u8; 32], [u8; 32])> {
    if rq.len() < 15 + 64 || !equal(&rq[..15], b"nunatak/request") || !equal(&rq[15..79], tr) {
        return None;
    }
    let (plan, at) = Plan::decode(rq, 79)?;
    if rq.len() != at + 64 {
        return None;
    }
    let (mut n1, mut n2) = ([0u8; 32], [0u8; 32]);
    n1.copy_from_slice(&rq[at..at + 32]);
    n2.copy_from_slice(&rq[at + 32..at + 64]);
    Some((plan, n1, n2))
}

/// What the engine reads of a party's key: its pair keys and key pieces (entry i for each piece i that it holds),
/// the matrix A and the key's hash tr.
pub struct Keys<'a> {
    /// The party's number.
    pub party: usize,
    /// Pair keys, by the party that lacks them.
    pub pair: &'a [Key; 3],
    /// Pieces of s1 (1280 values mod q).
    pub s1: &'a [Vec<u32>; 3],
    /// Pieces of s2 (1536 values mod q).
    pub s2: &'a [Vec<u32>; 3],
    /// The matrix A.
    pub a: &'a Matrix,
    /// The hash of the public key.
    pub tr: &'a [u8; 64],
}

/// Planes of several items, side by side: plane p of the result is plane p of each item in turn.
fn join(items: &[Planes]) -> Planes {
    let (count, mut words) = (items[0].count(), 0);
    for i in 0..items.len() {
        words += items[i].words;
    }
    let mut out = Planes::zero(count, words);
    let mut offset = 0;
    for i in 0..items.len() {
        for p in 0..count {
            for w in 0..items[i].words {
                out.set(p, offset + w, items[i].get(p, w));
            }
        }
        offset += items[i].words;
    }
    out
}

/// The nonce piece under a pair key of the nonce at place nonce of the plan.
fn nonce_piece(key: &Key, sid: &Sid, plan: &Plan, nonce: usize) -> NoncePiece {
    if nonce < plan.fresh {
        NoncePiece::expand(key, sid, nonce as u32)
    } else {
        let old = plan.old[nonce - plan.fresh];
        NoncePiece::expand(key, &old.sid, old.number)
    }
}

/// The indices of one piece on the nonce side of all fresh nonces, bitsliced; for piece C, plus one.
fn nonce_indices(key: &Key, sid: &Sid, plan: &Plan, common: bool) -> Planes {
    let mut all = Vec::with_capacity(plan.fresh * NONCE_LEN);
    for j in 0..plan.fresh {
        let mut values = NoncePiece::expand(key, sid, j as u32).indices();
        all.extend_from_slice(&values);
        values.zeroize();
    }
    if common {
        plus_one(&mut all, Side::Nonce);
    }
    let planes = Planes::slice(&all, Side::Nonce.width());
    all.zeroize();
    planes
}

/// r = I + 1 mod 2^n_b for each value.
fn plus_one(values: &mut [u32], side: Side) {
    let mask = (1u32 << side.width()) - 1;
    for i in 0..values.len() {
        values[i] = values[i].wrapping_add(1) & mask;
    }
}

/// The indices of one piece on the commitment side of all attempts, bitsliced. Pieces A and B add their eta;
/// piece C needs the rounding g of each attempt's nonce, and adds one.
fn commit_indices(key: &Key, sid: &Sid, a: &Matrix, plan: &Plan, rounding: Option<&[Vec<u8>]>) -> Planes {
    let mut all = Vec::with_capacity(plan.attempts.len() * COMMIT_LEN);
    for t in 0..plan.attempts.len() {
        let nonce = nonce_piece(key, sid, plan, plan.attempts[t]);
        let attempt = AttemptPiece::expand(key, sid, t as u32);
        let shift = match rounding {
            Some(g) => Some(&g[plan.attempts[t]][..]),
            None => None,
        };
        let mut w = pieces::commitment(a, &nonce, &attempt, shift);
        let mut x = pieces::commit_x(&w, &attempt.dither2, shift.is_some());
        let mut values = attempt_indices(key, sid, t as u32, &x, shift.is_some());
        all.extend_from_slice(&values);
        w.zeroize();
        x.zeroize();
        values.zeroize();
    }
    if rounding.is_some() {
        plus_one(&mut all, Side::Commit);
    }
    let planes = Planes::slice(&all, Side::Commit.width());
    all.zeroize();
    planes
}

/// The indices of attempt t's X' of one piece, with its eta added unless the piece is C (common).
fn attempt_indices(key: &Key, sid: &Sid, t: u32, x: &[u64], common: bool) -> Vec<u32> {
    if common {
        return pieces::commit_indices(x, None);
    }
    let mut eta = pieces::eta(key, sid, t);
    let values = pieces::commit_indices(x, Some(&eta));
    eta.zeroize();
    values
}

/// The stream of a side's draws for item i, under the label "nunatak/adder-nonce" or "nunatak/adder-commit".
fn draw_stream(key: &Key, sid: &Sid, side: Side, i: u32) -> Stream {
    match side {
        Side::Nonce | Side::BandNonce => stream(key, sid, b"nunatak/adder-nonce", i),
        Side::Commit | Side::BandCommit => stream(key, sid, b"nunatak/adder-commit", i),
    }
}

/// Seed A's draws for all items of a side.
fn first_draws(key: &Key, sid: &Sid, side: Side, items: usize) -> Draw {
    let words = if side == Side::Nonce { NONCE_WORDS } else { COMMIT_WORDS };
    let (mut carry, mut product, mut mask, mut masked) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
    for i in 0..items {
        let d = Draw::first(side, words, &mut draw_stream(key, sid, side, i as u32));
        carry.push(d.carry);
        product.push(d.product);
        mask.push(d.mask);
        masked.push(d.masked);
    }
    Draw { carry: join(&carry), product: join(&product), mask: join(&mask), masked: join(&masked) }
}

/// Seed B's masks for all items of a side.
fn second_masks(key: &Key, sid: &Sid, side: Side, items: usize) -> Planes {
    let words = if side == Side::Nonce { NONCE_WORDS } else { COMMIT_WORDS };
    let mut all = Vec::new();
    for i in 0..items {
        all.push(Draw::second(side, words, &mut draw_stream(key, sid, side, i as u32)));
    }
    join(&all)
}

/// Appends to each lane the slots of the coordinates that fall in it (coordinate c in lane c mod 16).
fn add_lanes(planes: &Planes, lanes: &mut [Vec<u8>]) {
    let (slots, coordinates) = (planes.count(), 64 * planes.words);
    for c in 0..coordinates {
        for s in 0..slots {
            lanes[c % LANES].push(((planes.get(s, c / 64) >> (c % 64)) & 1) as u8);
        }
    }
}

/// One lane-major table from the parts of the two sides (the nonce side may be absent).
fn table(nonce: Option<&Planes>, commit: &Planes) -> Plain {
    let size = lane_size(nonce) + lane_size(Some(commit));
    let mut lanes: Vec<Vec<u8>> = Vec::with_capacity(LANES);
    for _ in 0..LANES {
        lanes.push(Vec::with_capacity(size));
    }
    if let Some(p) = nonce {
        add_lanes(p, &mut lanes);
    }
    add_lanes(commit, &mut lanes);
    let mut out = Vec::with_capacity(LANES * size);
    for x in 0..LANES {
        out.extend_from_slice(&lanes[x]);
    }
    lanes.zeroize();
    Zeroizing::new(out)
}

/// The slots that the planes of one side add to each lane, so that no lane grows in place.
fn lane_size(planes: Option<&Planes>) -> usize {
    match planes {
        Some(p) => p.data.len() * 64 / LANES,
        None => 0,
    }
}

/// The shape of one lane of a proof, for this many fresh nonces and attempts.
fn lane_shape(proof: Proof, fresh: usize, attempts: usize) -> Shape {
    let mut products = Vec::new();
    let (nonce, commit) = (adder::shape(Side::Nonce, proof), adder::shape(Side::Commit, proof));
    for _ in 0..fresh * NONCE_LEN / LANES {
        products.extend_from_slice(&nonce);
    }
    for _ in 0..attempts * COMMIT_LEN / LANES {
        products.extend_from_slice(&commit);
    }
    Shape { products }
}

/// The factors and linear parts of one party's view of a proof, as two lane-major tables.
fn tables(nonce: Option<&Part>, commit: &Part) -> (Plain, Plain) {
    match nonce {
        Some(p) => (table(Some(&p.factors), &commit.factors), table(Some(&p.linear), &commit.linear)),
        None => (table(None, &commit.factors), table(None, &commit.linear)),
    }
}

/// The dealer's view of both signers' halves of the nonce side, if it has fresh nonces.
fn nonce_shares(nonce: Option<&Dealing>) -> (Option<Shares>, Option<Shares>) {
    match nonce {
        Some(n) => (Some(n.first()), Some(n.second())),
        None => (None, None),
    }
}

/// The part of the dealer's proof on the nonce side for one signer's view, if it has fresh nonces.
fn nonce_dealer_part(nonce: Option<&Dealing>, shares: Option<&Shares>, v_side: bool) -> Option<Part> {
    match (nonce, shares) {
        (Some(n), Some(s)) if v_side => Some(adder::dealer_part(Side::Nonce, &n.ib, &n.dealt.carry, s, true)),
        (Some(n), Some(s)) => Some(adder::dealer_part(Side::Nonce, &n.ia, &n.draw.carry, s, false)),
        _ => None,
    }
}

/// The coins of a proof: the seed of the weights, then rho_1 to rho_LEVELS.
pub struct Coins {
    /// The first coin.
    pub weights: [u8; 32],
    /// The later coins.
    pub points: Vec<Gf256>,
}

impl Coins {
    /// Hidden coins, drawn from the seed of the proof's two verifiers.
    fn hidden(key: &Key, sid: &Sid, label: &[u8]) -> Coins {
        let mut s = stream(key, sid, label, 0);
        let mut weights = [0u8; 32];
        s.squeeze(&mut weights);
        let mut points = Vec::with_capacity(LEVELS);
        for _ in 0..LEVELS {
            points.push(Gf256::coin(&mut s));
        }
        Coins { weights, points }
    }

    /// The coin that level i (from 1) takes.
    fn at(&self, level: usize) -> Coin<Gf256> {
        if level == 1 { Coin::Weights(self.weights) } else { Coin::Point(self.points[level - 2]) }
    }

    /// Coin i (from 0; the one that level i + 1 takes) as a field element, for its tag.
    fn value(&self, i: usize) -> Gf256 {
        if i == 0 { Gf256::from_bytes(&self.weights).unwrap_or(Gf256::zero()) } else { self.points[i - 1] }
    }

    /// The last coin, which the prover never sees.
    fn last(&self) -> Gf256 {
        self.points[LEVELS - 1]
    }
}

/// The keys (Delta, beta_0 .. beta_{LEVELS - 1}) of the one-time tags on the coins that a prover is shown, from
/// the seed of the prover and the dealer.
fn coin_keys(key: &Key, sid: &Sid, label: &[u8]) -> (Gf256, Vec<Gf256>) {
    let mut s = stream(key, sid, label, 0);
    let delta = Gf256::draw(&mut s);
    let mut betas = Vec::with_capacity(LEVELS);
    for _ in 0..LEVELS {
        betas.push(Gf256::draw(&mut s));
    }
    (delta, betas)
}

/// The digests of the dealer's proof under Fiat-Shamir: g_0 of the dealt bits and g_i of level i, all under the salt
/// of seed B. [chain_coin] draws the coins from them.
struct Chain {
    salt: Key,
    sid: Sid,
    digests: Vec<u8>,
}

impl Chain {
    fn new(kb: &Key, sid: &Sid, dealt: &[u8]) -> Chain {
        let mut salt = [0u8; 32];
        stream(kb, sid, b"nunatak/salt", 0).squeeze(&mut salt);
        let mut digests = Vec::with_capacity(64 * (LEVELS + 1));
        digests.extend_from_slice(&named_digest(&salt, sid, 0, dealt));
        Chain { salt, sid: *sid, digests }
    }

    /// Adds the digest of a level.
    fn add(&mut self, level: &[u8]) {
        let index = (self.digests.len() / 64) as u8;
        let g = named_digest(&self.salt, &self.sid, index, level);
        self.digests.extend_from_slice(&g);
    }
}

/// Digest i of the dealer's proof: Digest(salt, sid || i || x), with i one byte (0 for the dealt bytes, then the
/// level), so that one call of the oracle tests one batch's salt at one place of the chain.
fn named_digest(salt: &Key, sid: &Sid, index: u8, x: &[u8]) -> [u8; 64] {
    let mut data = Vec::with_capacity(sid.len() + 1 + x.len());
    data.extend_from_slice(sid);
    data.push(index);
    data.extend_from_slice(x);
    let g = hash::digest(salt, &data);
    data.zeroize();
    g
}

/// The coin that follows a chain of digests g_0 .. g_k. After g_0 it is the oracle's own stream H'(sid, g_0), which
/// gives the weights. Each later coin reads the coins before it: rho_i is drawn from H'(sid, x_i), where x_1 is g_0,
/// the first 32 bytes of H'(sid, g_0) and g_1, and x_(i+1) is x_i, the 32 bytes of rho_i and g_(i+1). So a prover
/// cannot ask for a later coin before it holds the earlier ones.
fn chain_coin(sid: &Sid, digests: &[u8]) -> Coin<Gf256> {
    let mut first = [0u8; 64];
    first.copy_from_slice(&digests[..64]);
    let count = digests.len() / 64;
    if count == 1 {
        return Coin::Oracle(*sid, first);
    }
    let mut input = Vec::with_capacity(96 * count);
    input.extend_from_slice(&first);
    let head = hash::coin_head(sid, &first);
    input.extend_from_slice(&head);
    let mut rho = Gf256::zero();
    for i in 1..count {
        input.extend_from_slice(&digests[64 * i..64 * i + 64]);
        rho = Gf256::point(sid, &input);
        let mut bytes = [0u8; 32];
        rho.to_bytes(&mut bytes);
        input.extend_from_slice(&bytes);
    }
    input.zeroize();
    Coin::Point(rho)
}

/// The last coin of the dealer's proof, from the whole chain of digests.
fn last_point(sid: &Sid, digests: &[u8]) -> Result<Gf256, Abort> {
    match chain_coin(sid, digests) {
        Coin::Point(p) => Ok(p),
        Coin::Weights(_) | Coin::Oracle(_, _) => Err(Abort::Malformed),
    }
}

/// The coin for a level of the dealer's proof, from the digests before it, g_0 to g_(level - 1).
fn chain_coin_at(sid: &Sid, digests: &[u8], level: usize) -> Coin<Gf256> {
    chain_coin(sid, &digests[..64 * level])
}

/// E1 as V1 of the dealer's proof: every level, under the coins of the chain of digests that the dealer sent.
fn first_levels(
    v1: proof::First<Gf256>,
    sid: &Sid,
    digests: &[u8],
    with_p: Stream,
) -> Result<proof::First<Gf256>, Abort> {
    let mut v1 = v1;
    let mut with_p = with_p;
    let (mut ok, mut why) = (true, Abort::Proof);
    for level in 1..=LEVELS {
        if ok {
            let step = v1.level(chain_coin_at(sid, digests, level), &mut with_p);
            if let Err(e) = step {
                ok = false;
                why = e;
            }
        }
    }
    if !ok {
        return Err(why);
    }
    Ok(v1)
}

/// A coin as the 32 bytes that one signer shows the other. The oracle's stream is never shown.
fn coin_bytes(coin: &Coin<Gf256>) -> Result<[u8; 32], Abort> {
    let mut out = [0u8; 32];
    match coin {
        Coin::Weights(w) => out = *w,
        Coin::Point(p) => p.to_bytes(&mut out),
        Coin::Oracle(_, _) => return Err(Abort::Malformed),
    }
    Ok(out)
}

/// One side's values at the dealer.
struct Dealing {
    side: Side,
    ia: Planes,
    ib: Planes,
    draw: Draw,
    mask2: Planes,
    dealt: Dealt,
}

fn dealing(side: Side, ka: &Key, kb: &Key, sid: &Sid, ia: Planes, ib: Planes, items: usize) -> Dealing {
    let draw = first_draws(ka, sid, side, items);
    let mask2 = second_masks(kb, sid, side, items);
    let dealt = adder::deal(side, &ia, &ib, &draw, &mask2);
    Dealing { side, ia, ib, draw, mask2, dealt }
}

impl Dealing {
    fn first(&self) -> Shares {
        Shares::first(self.side, &self.ia, &self.draw)
    }

    fn second(&self) -> Shares {
        Shares::second(self.side, &self.ib, &self.dealt, &self.mask2)
    }
}

/// Pads a part with seed J's stream, and appends a MAC on the padded bytes under a key of the same seed.
fn seal(key: &Key, sid: &Sid, label: &[u8], number: u32, plain: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(plain.len() + 32);
    out.extend_from_slice(plain);
    pad(key, sid, label, number, &mut out);
    let tag = hash::mac(&link_key(key, sid), label, &out);
    out.extend_from_slice(&tag);
    out
}

/// The key of the MACs on sealed parts, from seed J.
fn link_key(key: &Key, sid: &Sid) -> Zeroizing<Key> {
    let mut mac_key = [0u8; 32];
    stream(key, sid, b"nunatak/link-mac", 0).squeeze(&mut mac_key);
    Zeroizing::new(mac_key)
}

/// The plain bytes of a sealed part, wiped on drop, or Abort::Mac.
fn unseal(key: &Key, sid: &Sid, label: &[u8], number: u32, sealed: &[u8]) -> Result<Plain, Abort> {
    if sealed.len() < 32 {
        return Err(Abort::Malformed);
    }
    let (body, tag) = sealed.split_at(sealed.len() - 32);
    if !ct::open(equal(&hash::mac(&link_key(key, sid), label, body), tag)) {
        return Err(Abort::Mac);
    }
    let mut out = body.to_vec();
    pad(key, sid, label, number, &mut out);
    Ok(Zeroizing::new(out))
}

/// XORs bytes with the pad of seed J for one label and number.
fn pad(key: &Key, sid: &Sid, label: &[u8], number: u32, bytes: &mut [u8]) {
    let mut s = stream(key, sid, label, number);
    let mut p = vec![0u8; bytes.len()];
    s.squeeze(&mut p);
    for i in 0..bytes.len() {
        bytes[i] ^= p[i];
    }
    p.zeroize();
}

/// a followed by b, in a vector of the exact size.
fn joined(a: &[u8], b: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(a.len() + b.len());
    out.extend_from_slice(a);
    out.extend_from_slice(b);
    out
}

/// Appends more to out in a new vector of the exact size and wipes the old one, since a vector that grows in place
/// may leave a copy of its bytes in freed memory.
fn append(out: &mut Vec<u8>, more: &[u8]) {
    let next = joined(out, more);
    out.zeroize();
    *out = next;
}

/// Appends a field element.
fn put(out: &mut Vec<u8>, x: &Gf256) {
    let mut b = [0u8; FIELD];
    x.to_bytes(&mut b);
    out.extend_from_slice(&b);
}

/// Reads a field element at place at, and moves the place.
fn get(bytes: &[u8], at: &mut usize) -> Result<Gf256, Abort> {
    let slice = bytes.get(*at..*at + FIELD).ok_or(Abort::Malformed)?;
    *at += FIELD;
    Gf256::from_bytes(slice).ok_or(Abort::Malformed)
}

/// Reads n field elements at place at, and moves the place past those read.
fn gets(bytes: &[u8], at: &mut usize, n: usize) -> Result<CoinTags, Abort> {
    let mut out = Vec::with_capacity(n);
    let (mut ok, mut why) = (true, Abort::Malformed);
    for _ in 0..n {
        if ok {
            let step = get_into(bytes, at, &mut out);
            if let Err(e) = step {
                ok = false;
                why = e;
            }
        }
    }
    let out = Zeroizing::new(out);
    if !ok {
        return Err(why);
    }
    Ok(out)
}

/// Reads a field element at place at into out, and moves the place.
fn get_into(bytes: &[u8], at: &mut usize, out: &mut Vec<Gf256>) -> Result<(), Abort> {
    out.push(get(bytes, at)?);
    Ok(())
}

/// Reads n bytes at place at, and moves the place.
fn take<'b>(bytes: &'b [u8], at: &mut usize, n: usize) -> Result<&'b [u8], Abort> {
    // The test comes before the sum, since n may be a length from the network.
    if *at > bytes.len() || n > bytes.len() - *at {
        return Err(Abort::Malformed);
    }
    let slice = &bytes[*at..*at + n];
    *at += n;
    Ok(slice)
}

/// Reads a flag of a body at place at, one byte that is 0 or 1, and moves the place. The flags give the body's
/// structure, which is public.
fn read_flag(body: &[u8], at: &mut usize) -> Result<bool, Abort> {
    let flag = ct::open(take(body, at, 1)?[0]);
    if flag > 1 {
        return Err(Abort::Malformed);
    }
    Ok(flag == 1)
}

/// Whether two byte strings are equal, with no early exit: every byte is read, and only the verdict depends on
/// their values.
pub fn equal(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut diff = 0u8;
    for i in 0..a.len() {
        diff |= a[i] ^ b[i];
    }
    diff == 0
}

/// Bytes of each level message of a proof with this shape.
fn level_bytes(shape: &Shape) -> Vec<usize> {
    let counts = proof::sent(shape.slots());
    let mut out = Vec::new();
    for i in 0..counts.len() {
        out.push(counts[i] * FIELD);
    }
    out
}

/// The dealer's one message for a request that E1's tag and E2's follow: a sealed part for E1 and one for E2. The
/// dealer keeps nothing, and equal requests get equal replies.
pub fn dealer(keys: &Keys, tagged: &[u8]) -> Result<(Vec<u8>, Vec<u8>), Abort> {
    ct::wiped!(48 << 10, {
        let deal = Deal::new(keys, tagged)?;
        let dealt = dealt_bytes(deal.nonce.as_ref(), &deal.commit);
        let views = deal.views();
        let run = run_levels(deal.own_proof(&views, &dealt)?, &deal.sid)?;
        let (for_first, for_second) = deal.proof_parts(&views, run)?;
        Ok(deal.sealed(keys, &for_first, &dealt, &for_second))
    })
}

/// What the dealer makes of a request: the plan, the batch's name, the pair keys of pieces A and B, and the
/// dealings of the nonce side (if the plan has fresh nonces) and of the commitment side.
struct Deal {
    plan: Plan,
    sid: Sid,
    ka: Key,
    kb: Key,
    nonce: Option<Dealing>,
    commit: Dealing,
}

/// Both signers' halves as the dealer sees them: E1's and E2's on the nonce side, if any, and on the commitment
/// side.
struct Views {
    n1: Option<Shares>,
    n2: Option<Shares>,
    c1: Shares,
    c2: Shares,
}

impl Deal {
    /// The dealings for a request under this key in which this party is the dealer, once both signers' tags hold.
    fn new(keys: &Keys, tagged: &[u8]) -> Result<Deal, Abort> {
        if tagged.len() < 2 * REQUEST_TAG {
            return Err(Abort::Malformed);
        }
        let (rq, both) = tagged.split_at(tagged.len() - 2 * REQUEST_TAG);
        let (plan, _, _) = read_request(keys.tr, rq).ok_or(Abort::Malformed)?;
        if plan.roles.dealer != keys.party {
            return Err(Abort::Order);
        }
        let sid = hash::sid(rq);
        let ka = keys.pair[plan.roles.a()];
        let kb = keys.pair[plan.roles.b()];
        let one = equal(&request_tag(&ka, &sid, true), &both[..REQUEST_TAG]);
        let two = equal(&request_tag(&kb, &sid, false), &both[REQUEST_TAG..]);
        if !ct::open(one & two) {
            return Err(Abort::Mac);
        }
        let nonce = nonce_dealing(&ka, &kb, &sid, &plan);
        let ia = commit_indices(&ka, &sid, keys.a, &plan, None);
        let ib = commit_indices(&kb, &sid, keys.a, &plan, None);
        let commit = dealing(Side::Commit, &ka, &kb, &sid, ia, ib, plan.attempts.len());
        Ok(Deal { plan, sid, ka, kb, nonce, commit })
    }

    /// Both signers' halves.
    fn views(&self) -> Views {
        let (n1, n2) = nonce_shares(self.nonce.as_ref());
        Views { n1, n2, c1: self.commit.first(), c2: self.commit.second() }
    }

    /// The dealer's own proof before its first level, under Fiat-Shamir on the dealt bytes: u from E1's view and v
    /// from E2's.
    fn own_proof(&self, views: &Views, dealt: &[u8]) -> Result<DealerRun, Abort> {
        let (nonce, commit) = (self.nonce.as_ref(), &self.commit);
        let u_nonce = nonce_dealer_part(nonce, views.n1.as_ref(), false);
        let u_commit = adder::dealer_part(Side::Commit, &commit.ia, &commit.draw.carry, &views.c1, false);
        let v_nonce = nonce_dealer_part(nonce, views.n2.as_ref(), true);
        let v_commit = adder::dealer_part(Side::Commit, &commit.ib, &commit.dealt.carry, &views.c2, true);
        let shape = lane_shape(Proof::Dealer, self.plan.fresh, self.plan.attempts.len());
        let (u, _) = tables(u_nonce.as_ref(), &u_commit);
        let (v, _) = tables(v_nonce.as_ref(), &v_commit);
        Ok(DealerRun {
            prover: proof::Prover::<Gf256>::new(&shape, &u, &v)?,
            with_v1: stream(&self.ka, &self.sid, b"nunatak/proof-dealer", 0),
            with_v2: stream(&self.kb, &self.sid, b"nunatak/proof-dealer", 0),
            chain: Chain::new(&self.kb, &self.sid, dealt),
            levels: Vec::new(),
        })
    }

    /// The proofs' bytes for E1 (the digests, E2's proof's final values and coin tags) and for E2 (the levels,
    /// E1's proof's final values and coin tags), from the dealer's own proof after its last level and its part as V1
    /// of each signer's proof, with the coins of the seed that the dealer shares with the other signer.
    fn proof_parts(&self, views: &Views, run: DealerRun) -> Result<(Plain, Plain), Abort> {
        let (ka, kb, sid, plan) = (&self.ka, &self.kb, &self.sid, &self.plan);
        let one = verifier_one(ka, kb, sid, true, plan, views.n1.as_ref(), &views.c1)?;
        let two = verifier_one(kb, ka, sid, false, plan, views.n2.as_ref(), &views.c2)?;
        let for_first = joined(&run.chain.digests, &final_bytes(&two.0, &two.1));
        let for_second = joined(&run.levels, &final_bytes(&one.0, &one.1));
        Ok((Zeroizing::new(for_first), Zeroizing::new(for_second)))
    }

    /// The sealed parts: for E1 its proofs' bytes and its signing tags, for E2 the dealt bytes, its proofs' bytes
    /// and its signing tags.
    fn sealed(&self, keys: &Keys, for_first: &[u8], dealt: &[u8], for_second: &[u8]) -> (Vec<u8>, Vec<u8>) {
        let to_first = Zeroizing::new(joined(for_first, &signing_tags(keys, &self.plan, &self.sid, true)));
        let proofs = Zeroizing::new(joined(dealt, for_second));
        let to_second = Zeroizing::new(joined(&proofs, &signing_tags(keys, &self.plan, &self.sid, false)));
        (
            seal(&self.ka, &self.sid, b"nunatak/dealer", 0, &to_first),
            seal(&self.kb, &self.sid, b"nunatak/dealer", 0, &to_second),
        )
    }
}

/// The evaluator of the nonce side for a signer's shares, if the plan has fresh nonces.
fn nonce_evaluator(
    nonce: Option<Shares>,
    first: bool,
    common: &Key,
    sid: &Sid,
    plan: &Plan,
) -> Option<Box<Evaluator>> {
    match nonce {
        Some(shares) => {
            Some(Box::new(Evaluator::new(Side::Nonce, first, shares, nonce_indices(common, sid, plan, true))))
        }
        None => None,
    }
}

/// The piece that a signer shares with the dealer: A for E1, B for E2.
fn own_piece(roles: Roles, first: bool) -> usize {
    if first { roles.a() } else { roles.b() }
}

/// The dealt bits of both sides as the dealer sends them: the nonce side's, if any, then the commitment side's.
fn dealt_bytes(nonce: Option<&Dealing>, commit: &Dealing) -> Plain {
    let mut dealt = Vec::with_capacity(dealt_size(nonce) + dealt_size(Some(commit)));
    if let Some(n) = nonce {
        n.dealt.encode(Side::Nonce, &mut dealt);
    }
    commit.dealt.encode(Side::Commit, &mut dealt);
    Zeroizing::new(dealt)
}

/// Bytes of the dealt bits of one side, if it is dealt.
fn dealt_size(dealing: Option<&Dealing>) -> usize {
    match dealing {
        Some(d) => Dealt::bytes(d.side, d.ia.words),
        None => 0,
    }
}

/// The dealing of the nonce side, if the plan has fresh nonces.
fn nonce_dealing(ka: &Key, kb: &Key, sid: &Sid, plan: &Plan) -> Option<Dealing> {
    if plan.fresh == 0 {
        return None;
    }
    let (ia, ib) = (nonce_indices(ka, sid, plan, false), nonce_indices(kb, sid, plan, false));
    Some(dealing(Side::Nonce, ka, kb, sid, ia, ib, plan.fresh))
}

/// The coin that a signer shows for level i: the seed of the weights for the first, a point for the others.
fn coin_of(i: usize, value: &[u8], x: Gf256) -> Coin<Gf256> {
    if i == 0 {
        let mut seed = [0u8; 32];
        seed.copy_from_slice(value);
        Coin::Weights(seed)
    } else {
        Coin::Point(x)
    }
}

/// A verifier's final values (u', z1') and its tags on the coins, as the dealer sends them.
fn final_bytes(last: &(Gf256, Gf256), tags: &[Gf256]) -> Plain {
    let mut out = Vec::with_capacity(FIELD * (2 + tags.len()));
    put(&mut out, &last.0);
    put(&mut out, &last.1);
    for i in 0..tags.len() {
        put(&mut out, &tags[i]);
    }
    Zeroizing::new(out)
}

/// w1-hat of each of count attempts, from the outputs of the commitment side.
fn masked_of(values: &[u32], count: usize) -> Vec<Vec<u8>> {
    let mut masked = Vec::new();
    for t in 0..count {
        masked.push(w1_of(values, t));
    }
    masked
}

/// The COMMIT_LEN values of attempt t among the outputs of the commitment side, as bytes.
fn w1_of(values: &[u32], t: usize) -> Vec<u8> {
    let mut w1 = vec![0u8; COMMIT_LEN];
    for i in 0..COMMIT_LEN {
        w1[i] = values[t * COMMIT_LEN + i] as u8;
    }
    w1
}

/// The dealer's own proof in progress: the prover, the streams that it shares with V1 and V2, the chain of
/// digests, and the levels so far.
struct DealerRun {
    prover: proof::Prover<Gf256>,
    with_v1: Stream,
    with_v2: Stream,
    chain: Chain,
    levels: Vec<u8>,
}

/// The dealer's own proof under Fiat-Shamir: every level.
fn run_levels(run: DealerRun, sid: &Sid) -> Result<DealerRun, Abort> {
    let mut run = run;
    let (mut ok, mut why) = (true, Abort::Proof);
    for _ in 0..LEVELS {
        if ok {
            let step = run.level(sid);
            if let Err(e) = step {
                ok = false;
                why = e;
            }
        }
    }
    if !ok {
        return Err(why);
    }
    Ok(run)
}

impl DealerRun {
    /// One level under Fiat-Shamir: the coin from the chain so far, then the level's bytes added to the chain and to
    /// the levels.
    fn level(&mut self, sid: &Sid) -> Result<(), Abort> {
        let mut level =
            self.prover.level(chain_coin(sid, &self.chain.digests), &mut self.with_v1, &mut self.with_v2)?;
        self.chain.add(&level);
        append(&mut self.levels, &level);
        level.zeroize();
        Ok(())
    }
}

/// The label of a purpose for a signer: "nunatak/PURPOSE-first" for E1, "nunatak/PURPOSE-second" for E2.
fn label(purpose: &str, first: bool) -> Vec<u8> {
    let mut out = b"nunatak/".to_vec();
    out.extend_from_slice(purpose.as_bytes());
    if first {
        out.extend_from_slice(b"-first");
    } else {
        out.extend_from_slice(b"-second");
    }
    out
}

/// The dealer as V1 of a signer's proof: the final values (u', z1') and the tags on the coins that the other
/// signer shows. own is the key that the dealer shares with the prover, other the key it shares with V2.
fn verifier_one(
    own: &Key,
    other: &Key,
    sid: &Sid,
    who: bool,
    plan: &Plan,
    nonce: Option<&Shares>,
    commit: &Shares,
) -> Result<((Gf256, Gf256), CoinTags), Abort> {
    let shape = lane_shape(Proof::First, plan.fresh, plan.attempts.len());
    let n_part = match nonce {
        Some(s) => Some(adder::signer_dealer(Side::Nonce, s)),
        None => None,
    };
    let c_part = adder::signer_dealer(Side::Commit, commit);
    let (u, l1) = tables(n_part.as_ref(), &c_part);
    let mut v1 = proof::First::<Gf256>::new(&shape, &u, &l1)?;
    let coins = Coins::hidden(other, sid, &label("coins", who));
    let mut with_p = stream(own, sid, &label("proof", who), 0);
    let (mut ok, mut why) = (true, Abort::Proof);
    for level in 1..=LEVELS {
        if ok {
            let step = v1.level(coins.at(level), &mut with_p);
            if let Err(e) = step {
                ok = false;
                why = e;
            }
        }
    }
    if !ok {
        return Err(why);
    }
    let last = v1.finish(coins.last())?;
    let (mut delta, mut betas) = coin_keys(own, sid, &label("coin-keys", who));
    let mut tags = Vec::with_capacity(LEVELS);
    for i in 0..LEVELS {
        tags.push(delta.mul(coins.value(i)).add(betas[i]));
    }
    delta.zeroize();
    betas.zeroize();
    Ok((last, Zeroizing::new(tags)))
}

/// The key (Delta, beta) of the tag on eta of attempt t, from the seed of the dealer and the checking signer.
pub fn eta_key(key: &Key, sid: &Sid, t: u32) -> (tags::Gf256, tags::Gf256) {
    let (delta, beta) = hash::eta_key(key, sid, t);
    (tags::field_from(&delta, 0), tags::field_from(&beta, 0))
}

/// The dealer's tags for one signer's openings in signing: key tags on its own piece (A for E1, B for E2), then for
/// each attempt the tag on its eta, and the vector tags on its xi and xi'. The keys come from the seed that the
/// dealer shares with the other signer, who checks them.
fn signing_tags(keys: &Keys, plan: &Plan, sid: &Sid, first: bool) -> Plain {
    let piece = own_piece(plan.roles, first);
    let checker = own_piece(plan.roles, !first);
    let (own, key) = (&keys.pair[piece], &keys.pair[checker]);
    let chi = tags::Chi::of(key, sid);
    let masks = Zeroizing::new(tags::key_masks(key, sid));
    let key_tags = Zeroizing::new(tags::key_tags(&chi, &masks, &keys.s1[piece], &keys.s2[piece]));
    Zeroizing::new(joined(&encode_tags(&key_tags), &attempts_tags(keys.a, plan, sid, own, key, &chi)))
}

/// The dealer's tags on one signer's openings of every attempt, in order.
fn attempts_tags(a: &Matrix, plan: &Plan, sid: &Sid, own: &Key, key: &Key, chi: &tags::Chi) -> Plain {
    let mut out = Vec::with_capacity(plan.attempts.len() * ATTEMPT_TAGS);
    for t in 0..plan.attempts.len() {
        let mut one = attempt_tags(a, plan, sid, own, key, chi, t);
        out.extend_from_slice(&one);
        one.zeroize();
    }
    Zeroizing::new(out)
}

/// Tags as the dealer sends them, 27 bytes each.
fn encode_tags(all: &[tags::Tag]) -> Plain {
    let mut out = Vec::with_capacity(all.len() * tags::TAG_BYTES);
    for k in 0..all.len() {
        tags::encode(&all[k], &mut out);
    }
    Zeroizing::new(out)
}

/// The dealer's tags on one signer's openings of attempt t, under the checker's key: the tag on eta, then the nonce
/// tag and the commitment tag.
fn attempt_tags(
    a: &Matrix,
    plan: &Plan,
    sid: &Sid,
    own: &Key,
    key: &Key,
    chi: &tags::Chi,
    t: usize,
) -> Vec<u8> {
    let nonce = nonce_piece(own, sid, plan, plan.attempts[t]);
    let attempt = AttemptPiece::expand(own, sid, t as u32);
    let w = Zeroizing::new(pieces::commitment(a, &nonce, &attempt, None));
    let x = Zeroizing::new(pieces::commit_x(&w, &attempt.dither2, false));
    let (xi, xi2) = (Zeroizing::new(nonce.xi()), Zeroizing::new(pieces::commit_xi(&x)));
    let eta = Zeroizing::new(pieces::eta(own, sid, t as u32));
    let mut eta_key = eta_key(key, sid, t as u32);
    let mut out = Vec::with_capacity(ATTEMPT_TAGS);
    out.extend_from_slice(&tags::field_bytes(&tags::eta_tag(&eta_key.0, &eta_key.1, &eta)));
    let (mut mask, mut mask2) = tags::tag_masks(key, sid, t as u32);
    tags::encode(&tags::plus(&chi.apply(&xi, &vec![0u32; COMMIT_LEN]), &mask), &mut out);
    tags::encode(&tags::plus(&chi.apply(&vec![0u32; NONCE_LEN], &xi2), &mask2), &mut out);
    eta_key.0.zeroize();
    eta_key.1.zeroize();
    mask.zeroize();
    mask2.zeroize();
    out
}

/// What a signer keeps of a finished batch.
pub struct Prepared {
    /// The batch's name.
    pub sid: Sid,
    /// Its plan.
    pub plan: Plan,
    /// g of each fresh nonce, 1280 values below 8.
    pub rounding: Vec<Vec<u8>>,
    /// w1-hat of each attempt, 1536 values below 16.
    pub masked: Vec<Vec<u8>>,
    /// The dealer's signing tags for this signer, as sent.
    pub tags: Vec<u8>,
}

/// Round 0 of a batch at E1: the message to E2 (the plan and n1).
pub fn begin(plan: &Plan, n1: &[u8; 32]) -> Vec<u8> {
    let mut out = plan.encode();
    out.extend_from_slice(n1);
    out
}

/// E2's reading of round 0: the plan and n1. The caller checks that each old nonce is its own, unspent, under the
/// same roles, and finds its rounding g, and then answers with its own fresh n2 and its tag on the request.
pub fn read_begin(message: &[u8]) -> Result<(Plan, [u8; 32]), Abort> {
    let (plan, at) = Plan::decode(message, 0).ok_or(Abort::Malformed)?;
    if message.len() != at + 32 {
        return Err(Abort::Malformed);
    }
    let mut n1 = [0u8; 32];
    n1.copy_from_slice(&message[at..]);
    Ok((plan, n1))
}

/// A signer's halves on the commitment side, kept until the nonce side gives the rounding that piece C needs.
struct Held {
    shares: Shares,
}

/// A signer in a batch, from the dealer's part to the end of the check. Its optional parts lie in boxes, so that an
/// absent part carries no bytes of the stack into the heap.
pub struct Signer {
    first: bool,
    sid: Sid,
    plan: Plan,
    common: Key,
    a: Matrix,
    old_rounding: Vec<Vec<u8>>,
    swap: (Gf256, Gf256),
    last: [u8; 32],
    swapped: bool,
    peer_final: (Gf256, Gf256),
    shown_tags: Vec<Gf256>,
    tags: Vec<u8>,
    nonce: Option<Box<Evaluator>>,
    commit_held: Option<Box<Held>>,
    commit: Option<Box<Evaluator>>,
    nonce_got: Planes,
    commit_got: Planes,
    done: usize,
    sent: usize,
    prover: Option<Box<proof::Prover<Gf256>>>,
    verifier: Option<Box<proof::Second<Gf256>>>,
    own_coins: Vec<Coin<Gf256>>,
    own_keys: (Gf256, Vec<Gf256>),
    peer_coins: Coins,
    levels_sent: usize,
    peer_levels: usize,
    shown: usize,
    level_sizes: Vec<usize>,
    with_v1: Stream,
    with_v2: Stream,
    with_p: Stream,
    peer_ok: bool,
    transcript: Vec<u8>,
    count_sent: u32,
    count_got: u32,
    ended: bool,
    peer_ended: bool,
    failed: bool,
    #[cfg(feature = "cheat")]
    lie: Box<SignerLie>,
}

/// Openings of a plan: the nonce side's if it has fresh nonces, then the commitment side's.
fn total(plan: &Plan) -> usize {
    let nonce = if plan.fresh > 0 { Side::Nonce.openings() } else { 0 };
    nonce + Side::Commit.openings()
}

impl Signer {
    /// A signer's state from its views of both sides, with the dealer's part read.
    fn new(
        first: bool,
        keys: &Keys,
        plan: Plan,
        sid: Sid,
        old_rounding: Vec<Vec<u8>>,
        nonce: Option<Shares>,
        commit: Shares,
    ) -> Signer {
        let own = keys.pair[own_piece(plan.roles, first)];
        let common = keys.pair[plan.roles.c()];
        let fresh = plan.fresh;
        let nonce = nonce_evaluator(nonce, first, &common, &sid, &plan);
        let shape = lane_shape(Proof::First, fresh, plan.attempts.len());
        Signer {
            first,
            nonce_got: Planes::zero(Side::Nonce.openings(), fresh * NONCE_WORDS),
            commit_got: Planes::zero(Side::Commit.openings(), plan.attempts.len() * COMMIT_WORDS),
            own_keys: coin_keys(&own, &sid, &label("coin-keys", first)),
            peer_coins: Coins::hidden(&own, &sid, &label("coins", !first)),
            level_sizes: level_bytes(&shape),
            with_v1: stream(&own, &sid, &label("proof", first), 0),
            with_v2: stream(&common, &sid, &label("proof", first), 0),
            with_p: stream(&common, &sid, &label("proof", !first), 0),
            sid,
            common,
            a: keys.a.clone(),
            old_rounding,
            swap: (Gf256::zero(), Gf256::zero()),
            last: [0; 32],
            swapped: false,
            peer_final: (Gf256::zero(), Gf256::zero()),
            shown_tags: Vec::new(),
            tags: Vec::new(),
            nonce,
            commit_held: Some(Box::new(Held { shares: commit })),
            commit: None,
            done: 0,
            sent: 0,
            prover: None,
            verifier: None,
            own_coins: Vec::with_capacity(LEVELS),
            levels_sent: 0,
            peer_levels: 0,
            shown: 0,
            peer_ok: false,
            transcript: Vec::new(),
            count_sent: 0,
            count_got: 0,
            ended: false,
            peer_ended: false,
            failed: false,
            #[cfg(feature = "cheat")]
            lie: Box::default(),
            plan,
        }
    }

    /// Whether the current opening is the commitment side's. It builds that side when the nonce side ends.
    fn on_commit(&mut self) -> Result<bool, Abort> {
        let nonce_done = match &self.nonce {
            Some(e) => e.done() == Side::Nonce.openings(),
            None => true,
        };
        if nonce_done && self.commit.is_none() {
            self.start_commit()?;
        }
        Ok(nonce_done)
    }

    /// This signer's true half of the current opening.
    fn share(&mut self) -> Result<Vec<u64>, Abort> {
        if self.on_commit()? { share_of(&self.commit) } else { share_of(&self.nonce) }
    }

    /// The words of a half of the current opening.
    fn words(&mut self) -> Result<usize, Abort> {
        if self.on_commit()? { words_of(&self.commit) } else { words_of(&self.nonce) }
    }

    /// Opens the current value with the other signer's half.
    fn open(&mut self, half: &[u64]) -> Result<(), Abort> {
        if self.on_commit()? { open_side(&mut self.commit, half) } else { open_side(&mut self.nonce, half) }
    }

    /// The rounding g of every nonce of the plan: fresh ones from the nonce side, then the old ones.
    fn roundings(&self) -> Vec<Vec<u8>> {
        let mut all = Vec::new();
        if let Some(e) = &self.nonce {
            let mut values = e.output().unslice();
            for j in 0..self.plan.fresh {
                let mut g = vec![0u8; NONCE_LEN];
                for i in 0..NONCE_LEN {
                    g[i] = values[j * NONCE_LEN + i] as u8;
                }
                all.push(g);
            }
            values.zeroize();
        }
        for i in 0..self.old_rounding.len() {
            all.push(self.old_rounding[i].clone());
        }
        all
    }

    /// Builds the commitment side, once, from the roundings of the plan's nonces.
    fn start_commit(&mut self) -> Result<(), Abort> {
        let held = self.commit_held.take().ok_or(Abort::Order)?;
        let g = Zeroizing::new(self.roundings());
        let r = commit_indices(&self.common, &self.sid, &self.a, &self.plan, Some(&g));
        self.commit = Some(Box::new(Evaluator::new(Side::Commit, self.first, held.shares, r)));
        Ok(())
    }
}

/// The half of the next opening of a side.
fn share_of(side: &Option<Box<Evaluator>>) -> Result<Vec<u64>, Abort> {
    match side {
        Some(e) => Ok(e.share()),
        None => Err(Abort::Order),
    }
}

/// The words of a plane of a side.
fn words_of(side: &Option<Box<Evaluator>>) -> Result<usize, Abort> {
    match side {
        Some(e) => Ok(e.r().words),
        None => Err(Abort::Order),
    }
}

/// The next opening of a side, with the other signer's half.
fn open_side(side: &mut Option<Box<Evaluator>>, half: &[u64]) -> Result<(), Abort> {
    let done = match side {
        Some(e) => e.open(half),
        None => false,
    };
    if done { Ok(()) } else { Err(Abort::Order) }
}

/// E1's shares of the nonce side and the dealer's part of it in E1's view, if the plan has fresh nonces.
fn first_nonce(ka: &Key, sid: &Sid, plan: &Plan) -> (Option<Shares>, Vec<Part>) {
    let mut u = Vec::new();
    if plan.fresh == 0 {
        return (None, u);
    }
    let ia = nonce_indices(ka, sid, plan, false);
    let draw = first_draws(ka, sid, Side::Nonce, plan.fresh);
    let shares = Shares::first(Side::Nonce, &ia, &draw);
    u.push(adder::dealer_part(Side::Nonce, &ia, &draw.carry, &shares, false));
    (Some(shares), u)
}

/// E1: the dealer's reply (its part and the part for E2) gives the state and the first message to E2, which
/// carries the part for E2. E1 plays V1 of the dealer's proof at once. The state holds pair keys and streams, so it
/// comes in a box and leaves no copy in the caller's frames.
pub fn open_first(
    keys: &Keys,
    rq: &[u8],
    old_rounding: Vec<Vec<u8>>,
    part: &[u8],
    for_second: &[u8],
) -> Result<(Box<Signer>, Vec<u8>), Abort> {
    ct::wiped!(256 << 10, {
        let old_rounding = Zeroizing::new(old_rounding);
        let (plan, _, _) = read_request(keys.tr, rq).ok_or(Abort::Malformed)?;
        if plan.roles.first != keys.party || old_rounding.len() != plan.old.len() {
            return Err(Abort::Order);
        }
        let sid = hash::sid(rq);
        let ka = keys.pair[plan.roles.a()];
        let plain = unseal(&ka, &sid, b"nunatak/dealer", 0, part)?;
        let mut at = 0;
        let digests = take(&plain, &mut at, 64 * (LEVELS + 1))?;
        let peer_final = (get(&plain, &mut at)?, get(&plain, &mut at)?);
        let shown_tags = gets(&plain, &mut at, LEVELS)?;
        let (fresh, count) = (plan.fresh, plan.attempts.len());
        check_tags(&plain[at..], count)?;
        let (nonce, u) = first_nonce(&ka, &sid, &plan);
        let ia = commit_indices(&ka, &sid, keys.a, &plan, None);
        let draw = first_draws(&ka, &sid, Side::Commit, count);
        let commit = Shares::first(Side::Commit, &ia, &draw);
        let c_part = adder::dealer_part(Side::Commit, &ia, &draw.carry, &commit, false);
        let (uu, ll) = tables(u.first(), &c_part);
        let v1 = proof::First::<Gf256>::new(&lane_shape(Proof::Dealer, fresh, count), &uu, &ll)?;
        let v1 = first_levels(v1, &sid, digests, stream(&ka, &sid, b"nunatak/proof-dealer", 0))?;
        let rho = last_point(&sid, digests)?;
        let swap = v1.finish(rho)?;
        let signer = Signer::new(true, keys, plan, sid, old_rounding.to_vec(), nonce, commit);
        let mut signer = Box::new(signer);
        // The whole chain of digests opens the transcript, so that the signers' MACs bind every g_i.
        signer.transcript = digests.to_vec();
        signer.swap = swap;
        signer.last = coin_bytes(&Coin::Point(rho))?;
        signer.peer_final = peer_final;
        signer.shown_tags = shown_tags.to_vec();
        signer.tags = plain[at..].to_vec();
        let body = signer.write(&mut Zeroizing::new(Vec::new()))?;
        let mut message = (for_second.len() as u32).to_le_bytes().to_vec();
        message.extend_from_slice(for_second);
        message.extend_from_slice(&body);
        Ok((signer, message))
    })
}

/// E2: E1's first message, which carries the dealer's part for E2, gives the state and the reply. E2 checks the
/// part's MAC and layout and the MAC of E1's body, which take hashes alone, and then plays V2 of the dealer's proof.
/// The caller has tested the plan by valid (join does), has checked its old nonces and gives their roundings.
pub fn open_second(
    keys: &Keys,
    plan: Plan,
    n1: &[u8; 32],
    n2: &[u8; 32],
    old_rounding: Vec<Vec<u8>>,
    message: &[u8],
) -> Result<(Box<Signer>, Vec<u8>), Abort> {
    ct::wiped!(256 << 10, {
        let old_rounding = Zeroizing::new(old_rounding);
        if plan.roles.second != keys.party || old_rounding.len() != plan.old.len() {
            return Err(Abort::Order);
        }
        let sid = hash::sid(&request(keys.tr, &plan, n1, n2));
        let kb = keys.pair[plan.roles.b()];
        let mut at = 0;
        let b = take(message, &mut at, 4)?;
        let length = u32::from_le_bytes([b[0], b[1], b[2], b[3]]) as usize;
        let part = take(message, &mut at, length)?;
        let plain = unseal(&kb, &sid, b"nunatak/dealer", 0, part)?;
        let (fresh, count) = (plan.fresh, plan.attempts.len());
        let shape = lane_shape(Proof::Dealer, fresh, count);
        let sizes = level_bytes(&shape);
        let (transcript, mut at2) = chain_of(&kb, &sid, &plan, &plain, &sizes)?;
        let peer_final = (get(&plain, &mut at2)?, get(&plain, &mut at2)?);
        let shown_tags = gets(&plain, &mut at2, LEVELS)?;
        check_tags(&plain[at2..], count)?;
        let body = unframe(&keys.pair[plan.roles.c()], &sid, true, 0, &transcript, &message[at..])?;
        let (place, v, nonce) = second_nonce(&kb, &sid, &plan, &plain)?;
        let (dealt, next) =
            Dealt::decode(Side::Commit, count * COMMIT_WORDS, &plain, place).ok_or(Abort::Malformed)?;
        let ib = commit_indices(&kb, &sid, keys.a, &plan, None);
        let commit = Shares::second(Side::Commit, &ib, &dealt, &second_masks(&kb, &sid, Side::Commit, count));
        let c_part = adder::dealer_part(Side::Commit, &ib, &dealt.carry, &commit, true);
        let (vv, l2) = tables(v.first(), &c_part);
        let check = DealerCheck {
            v2: proof::Second::<Gf256>::new(&shape, &vv, &l2)?,
            with_p: stream(&kb, &sid, b"nunatak/proof-dealer", 0),
            at: next,
        };
        let check = check_levels(check, &plain, &sizes, &sid, &transcript)?;
        let rho = last_point(&sid, &transcript)?;
        let swap = check.v2.finish(rho)?;
        let signer = Signer::new(false, keys, plan, sid, old_rounding.to_vec(), nonce, commit);
        let mut signer = Box::new(signer);
        signer.transcript = transcript.to_vec();
        signer.swap = swap;
        signer.last = coin_bytes(&Coin::Point(rho))?;
        signer.peer_final = peer_final;
        signer.shown_tags = shown_tags.to_vec();
        signer.tags = plain[at2..].to_vec();
        let reply = signer.answer(&body)?.ok_or(Abort::Order)?;
        Ok((signer, reply))
    })
}

/// Refuses (Malformed) a signer's signing tags from the dealer unless they are the key tags and, for each of count
/// attempts, the tag on eta and two vector tags, with each value of a vector tag below q.
fn check_tags(bytes: &[u8], count: usize) -> Result<(), Abort> {
    let (keys, each) = (tags::KEY_TAGS * tags::TAG_BYTES, ATTEMPT_TAGS);
    if bytes.len() != keys + count * each {
        return Err(Abort::Malformed);
    }
    let mut all = true;
    for k in 0..tags::KEY_TAGS {
        all &= tags::decode(bytes, k * tags::TAG_BYTES).is_some();
    }
    for t in 0..count {
        let at = keys + t * each + tags::FIELD_BYTES;
        all &= tags::decode(bytes, at).is_some();
        all &= tags::decode(bytes, at + tags::TAG_BYTES).is_some();
    }
    if all { Ok(()) } else { Err(Abort::Malformed) }
}

/// E2's chain of digests of the dealer's proof, from the dealt bytes and the levels at the start of its part, and
/// the place after the levels.
fn chain_of(
    kb: &Key,
    sid: &Sid,
    plan: &Plan,
    plain: &[u8],
    sizes: &[usize],
) -> Result<(Plain, usize), Abort> {
    let dealt = Dealt::bytes(Side::Nonce, plan.fresh * NONCE_WORDS)
        + Dealt::bytes(Side::Commit, plan.attempts.len() * COMMIT_WORDS);
    let mut end = dealt;
    for i in 0..sizes.len() {
        end += sizes[i];
    }
    if plain.len() < end {
        return Err(Abort::Malformed);
    }
    let mut chain = Chain::new(kb, sid, &plain[..dealt]);
    let mut at = dealt;
    for i in 0..sizes.len() {
        chain.add(&plain[at..at + sizes[i]]);
        at += sizes[i];
    }
    Ok((Zeroizing::new(chain.digests.clone()), end))
}

/// E2's shares of the nonce side, from the dealt bits at the start of the dealer's part, with the dealer's part of
/// the nonce side in E2's view and the place after the bits; nothing if the plan has no fresh nonce.
fn second_nonce(
    kb: &Key,
    sid: &Sid,
    plan: &Plan,
    plain: &[u8],
) -> Result<(usize, Vec<Part>, Option<Shares>), Abort> {
    let mut v = Vec::new();
    if plan.fresh == 0 {
        return Ok((0, v, None));
    }
    let (dealt, next) =
        Dealt::decode(Side::Nonce, plan.fresh * NONCE_WORDS, plain, 0).ok_or(Abort::Malformed)?;
    let ib = nonce_indices(kb, sid, plan, false);
    let shares = Shares::second(Side::Nonce, &ib, &dealt, &second_masks(kb, sid, Side::Nonce, plan.fresh));
    v.push(adder::dealer_part(Side::Nonce, &ib, &dealt.carry, &shares, true));
    Ok((next, v, Some(shares)))
}

/// E2's part as V2 of the dealer's proof in progress: the verifier, the stream that it shares with the dealer, and
/// the place in the dealer's part.
struct DealerCheck {
    v2: proof::Second<Gf256>,
    with_p: Stream,
    at: usize,
}

/// E2 as V2 of the dealer's proof: every level, from the dealer's part, under the coins of its chain of digests.
fn check_levels(
    check: DealerCheck,
    plain: &[u8],
    sizes: &[usize],
    sid: &Sid,
    digests: &[u8],
) -> Result<DealerCheck, Abort> {
    let mut check = check;
    let (mut ok, mut why) = (true, Abort::Proof);
    for level in 1..=LEVELS {
        if ok {
            let step = check.level(plain, sizes[level - 1], chain_coin_at(sid, digests, level));
            if let Err(e) = step {
                ok = false;
                why = e;
            }
        }
    }
    if !ok {
        return Err(why);
    }
    Ok(check)
}

impl DealerCheck {
    /// One level: its bytes at the place, under its coin.
    fn level(&mut self, plain: &[u8], size: usize, coin: Coin<Gf256>) -> Result<(), Abort> {
        let bytes = take(plain, &mut self.at, size)?;
        self.v2.level(coin, bytes, &mut self.with_p)
    }
}

/// The key of the signers' MACs in the exchange, from seed C.
fn exchange_key(common: &Key, sid: &Sid) -> Zeroizing<Key> {
    let mut key = [0u8; 32];
    stream(common, sid, b"nunatak/exchange-mac", 0).squeeze(&mut key);
    Zeroizing::new(key)
}

/// The plain body of a message of the exchange, the body of this number from E1 (first) or E2. It takes the pad
/// off, and checks the MAC at the end, over the transcript and the body, before anything of the body is read.
fn unframe(
    common: &Key,
    sid: &Sid,
    first: bool,
    number: u32,
    transcript: &[u8],
    message: &[u8],
) -> Result<Plain, Abort> {
    if message.len() < 32 {
        return Err(Abort::Malformed);
    }
    let mut body = message.to_vec();
    pad(common, &hash::pad_name(sid, transcript), &label("pad", first), number, &mut body);
    let end = body.len() - 32;
    let mut tag = [0u8; 32];
    tag.copy_from_slice(&body[end..]);
    body.truncate(end);
    let body = Zeroizing::new(body);
    let data = Zeroizing::new(joined(transcript, &body));
    let mac = hash::mac(&exchange_key(common, sid), &label("body", first), &data);
    if !ct::open(equal(&mac, &tag)) {
        return Err(Abort::Mac);
    }
    Ok(body)
}

/// The most bodies that a signer takes from the other in one batch. Each body carries something new, so the other
/// checks stop a batch after 43 bodies at most; this bound shows in one line that the counters cannot overflow.
pub const MOST_BODIES: u32 = 1024;

/// Refuses (Order) a body past the bound, given how many the signer has taken.
fn within_bound(taken: u32) -> Result<(), Abort> {
    if taken >= MOST_BODIES { Err(Abort::Order) } else { Ok(()) }
}

impl Signer {
    /// The half of the current opening that this signer sends.
    fn half(&mut self) -> Result<Vec<u64>, Abort> {
        let half = self.share()?;
        #[cfg(feature = "cheat")]
        let half = self.lie.half(self.done, half);
        Ok(half)
    }

    /// Takes the other signer's message and gives the reply, or None once the batch is finished and nothing is left
    /// to send. A refusal ends the batch: each later call gives Order.
    pub fn exchange(&mut self, message: &[u8]) -> Result<Option<Vec<u8>>, Abort> {
        ct::wiped!(64 << 10, {
            if self.failed {
                return Err(Abort::Order);
            }
            self.failed = true;
            within_bound(self.count_got)?;
            let body =
                unframe(&self.common, &self.sid, !self.first, self.count_got, &self.transcript, message)?;
            let reply = self.answer(&body)?;
            self.failed = false;
            // A body of an honest signer always leaves something to send, until the batch is finished.
            if reply.is_none() && !self.finished() {
                self.failed = true;
                return Err(Abort::Order);
            }
            Ok(reply)
        })
    }

    /// The reply to a plain body whose MAC has held, or None if the reply would be empty.
    fn answer(&mut self, body: &[u8]) -> Result<Option<Vec<u8>>, Abort> {
        self.count_got += 1;
        let mut halves = Zeroizing::new(Vec::new());
        self.read(body, &mut halves)?;
        append(&mut self.transcript, body);
        let out = self.write(&mut halves)?;
        if out.len() == 5 {
            return Ok(None);
        }
        Ok(Some(out))
    }

    /// Whether the other signer still owes a message: false once both have ended, so that E1's last message is a
    /// delivery.
    pub fn awaits_reply(&self) -> bool {
        !(self.ended & self.peer_ended)
    }

    /// Whether the batch is done: both signers ended, each with the other's MAC and proof checked, and this signer
    /// has refused nothing.
    pub fn finished(&self) -> bool {
        self.ended && self.peer_ended && self.peer_ok && self.swapped && !self.failed
    }

    /// Reads a plain body, and appends to mine the halves that this signer had to send before it could open those
    /// received.
    fn read(&mut self, body: &[u8], mine: &mut Vec<Vec<u64>>) -> Result<(), Abort> {
        let mut at = 0;
        let flag = ct::open(take(body, &mut at, 1)?[0]);
        if flag != (!self.swapped) as u8 {
            return Err(Abort::Malformed);
        }
        if flag == 1 {
            self.read_swap(body, &mut at)?;
        }
        let count = ct::open(take(body, &mut at, 1)?[0]) as usize;
        let (mut ok, mut why) = (true, Abort::Malformed);
        for _ in 0..count {
            if ok {
                let step = self.read_half(body, &mut at, mine);
                if let Err(e) = step {
                    ok = false;
                    why = e;
                }
            }
        }
        if !ok {
            return Err(why);
        }
        if self.done == total(&self.plan) && self.prover.is_none() {
            self.start_proofs()?;
        }
        if read_flag(body, &mut at)? {
            self.read_coin(body, &mut at)?;
        }
        if read_flag(body, &mut at)? {
            self.read_level(body, &mut at)?;
        }
        if read_flag(body, &mut at)? {
            self.read_end(body, at)?;
            at += 32;
        }
        // Five bytes are the flags and the count alone: an empty body, which no signer sends.
        if at != body.len() || at == 5 {
            return Err(Abort::Malformed);
        }
        Ok(())
    }

    /// Reads the other signer's half of the current opening and opens it, after this signer's own half, which goes
    /// to mine if it is not yet sent.
    fn read_half(&mut self, body: &[u8], at: &mut usize, mine: &mut Vec<Vec<u64>>) -> Result<(), Abort> {
        if self.done == total(&self.plan) {
            return Err(Abort::Malformed);
        }
        if self.sent == self.done {
            let h = self.half()?;
            mine.push(h);
            self.sent += 1;
        }
        let words = self.words()?;
        let mut half = vec![0u64; words];
        let bytes = take(body, at, 8 * words)?;
        for w in 0..words {
            let mut word = [0u8; 8];
            word.copy_from_slice(&bytes[8 * w..8 * w + 8]);
            half[w] = u64::from_le_bytes(word);
        }
        let half = Zeroizing::new(half);
        self.record(&half);
        self.open(&half)?;
        self.done += 1;
        Ok(())
    }

    /// Keeps the other's half of the current opening, for the relations of its proof.
    fn record(&mut self, half: &[u64]) {
        let nonce_openings = if self.plan.fresh > 0 { Side::Nonce.openings() } else { 0 };
        let (planes, j) = if self.done < nonce_openings {
            (&mut self.nonce_got, self.done)
        } else {
            (&mut self.commit_got, self.done - nonce_openings)
        };
        for w in 0..half.len() {
            planes.set(j, w, half[w]);
        }
    }

    fn read_swap(&mut self, body: &[u8], at: &mut usize) -> Result<(), Abort> {
        let last = take(body, at, 32)?;
        let other = (get(body, at)?, get(body, at)?);
        if !ct::open(equal(last, &self.last)) {
            return Err(Abort::Proof);
        }
        // E1 holds (u', z1') of the dealer's proof and E2 holds (v', z2').
        if self.first {
            proof::accept(self.swap.0, other.0, self.swap.1, other.1)?;
        } else {
            proof::accept(other.0, self.swap.0, other.1, self.swap.1)?;
        }
        self.swapped = true;
        Ok(())
    }

    /// A coin of this signer's own proof, shown by the other signer under the dealer's tag.
    fn read_coin(&mut self, body: &[u8], at: &mut usize) -> Result<(), Abort> {
        let i = self.own_coins.len();
        if i == LEVELS || self.sent < total(&self.plan) || self.levels_sent < i {
            return Err(Abort::Order);
        }
        let value = take(body, at, 32)?;
        let tag = get(body, at)?;
        let x = Gf256::from_bytes(value).ok_or(Abort::Malformed)?;
        let (delta, beta) = (self.own_keys.0, self.own_keys.1[i]);
        if !ct::open(delta.mul(x).add(beta).sub(tag).is_zero()) {
            return Err(Abort::Tag);
        }
        self.own_coins.push(coin_of(i, value, x));
        Ok(())
    }

    /// A level of the other signer's proof, after the coin that this signer showed for it.
    fn read_level(&mut self, body: &[u8], at: &mut usize) -> Result<(), Abort> {
        let i = self.peer_levels;
        if i == LEVELS || self.shown <= i {
            return Err(Abort::Order);
        }
        let bytes = take(body, at, self.level_sizes[i])?;
        let coin = self.peer_coins.at(i + 1);
        let mut verifier = self.verifier.take().ok_or(Abort::Order)?;
        let step = verifier.level(coin, bytes, &mut self.with_p);
        self.verifier = Some(verifier);
        step?;
        self.peer_levels += 1;
        if self.peer_levels == LEVELS {
            let own = self.verifier.take().ok_or(Abort::Order)?.finish(self.peer_coins.last())?;
            let verdict = proof::accept(self.peer_final.0, own.0, self.peer_final.1, own.1);
            #[cfg(feature = "cheat")]
            let verdict = self.lie.verdict(verdict);
            verdict?;
            self.peer_ok = true;
        }
        Ok(())
    }

    /// The other signer's MAC over all messages, which ends its part.
    fn read_end(&mut self, body: &[u8], at: usize) -> Result<(), Abort> {
        let tag = body.get(at..at + 32).ok_or(Abort::Malformed)?;
        let data = Zeroizing::new(joined(&self.transcript, &body[..at]));
        let expected = hash::mac(&exchange_key(&self.common, &self.sid), &label("end", !self.first), &data);
        if self.peer_ended || !ct::open(equal(&expected, tag)) {
            return Err(Abort::Mac);
        }
        self.peer_ended = true;
        Ok(())
    }

    /// The own prover and the verifier of the other's proof, once every opening is done.
    fn start_proofs(&mut self) -> Result<(), Abort> {
        let shape = lane_shape(Proof::First, self.plan.fresh, self.plan.attempts.len());
        let mut own = (Vec::new(), Vec::new());
        let mut peer = Vec::new();
        if let Some(e) = &self.nonce {
            own.0.push(adder::signer_dealer(Side::Nonce, e.shares()));
            own.1.push(adder::signer_peer(Side::Nonce, self.first, e.r(), e.opened(), &self.nonce_got));
            peer.push(adder::signer_peer(Side::Nonce, !self.first, e.r(), e.opened(), &self.nonce_got));
        }
        let e = self.commit.as_ref().ok_or(Abort::Order)?;
        let (u, _) = tables(own.0.first(), &adder::signer_dealer(Side::Commit, e.shares()));
        let (v, _) = tables(
            own.1.first(),
            &adder::signer_peer(Side::Commit, self.first, e.r(), e.opened(), &self.commit_got),
        );
        let (pv, l2) = tables(
            peer.first(),
            &adder::signer_peer(Side::Commit, !self.first, e.r(), e.opened(), &self.commit_got),
        );
        self.prover = Some(Box::new(proof::Prover::new(&shape, &u, &v)?));
        self.verifier = Some(Box::new(proof::Second::new(&shape, &pv, &l2)?));
        Ok(())
    }

    /// Writes this signer's next body and the body's MAC, pads both under the name of the transcript so far, and keeps
    /// the plain body in the transcript.
    fn write(&mut self, mine: &mut Vec<Vec<u64>>) -> Result<Vec<u8>, Abort> {
        if self.done < total(&self.plan) && self.sent == self.done {
            let h = self.half()?;
            mine.push(h);
            self.sent += 1;
        }
        let first_message = self.count_sent == 0;
        let mut body = Vec::with_capacity(self.room(mine));
        body.push(first_message as u8);
        if first_message {
            body.extend_from_slice(&self.last);
            put(&mut body, &self.swap.0);
            put(&mut body, &self.swap.1);
        }
        body.push(mine.len() as u8);
        for i in 0..mine.len() {
            for w in 0..mine[i].len() {
                body.extend_from_slice(&mine[i][w].to_le_bytes());
            }
        }
        if let Err(e) = self.write_proofs(&mut body) {
            body.zeroize();
            return Err(e);
        }
        let end = !self.ended
            && self.levels_sent == LEVELS
            && self.peer_levels == LEVELS
            && self.peer_ok
            && self.swapped;
        body.push(end as u8);
        if end {
            let data = Zeroizing::new(joined(&self.transcript, &body));
            body.extend_from_slice(&hash::mac(
                &exchange_key(&self.common, &self.sid),
                &label("end", self.first),
                &data,
            ));
            self.ended = true;
        }
        if body.len() == 5 && !first_message {
            // Nothing to send: the body stays out of the transcript.
            return Ok(body);
        }
        let name = hash::pad_name(&self.sid, &self.transcript);
        append(&mut self.transcript, &body);
        // The body's own MAC, over the transcript before it and the body, which the other signer checks first.
        body.extend_from_slice(&hash::mac(
            &exchange_key(&self.common, &self.sid),
            &label("body", self.first),
            &self.transcript,
        ));
        pad(&self.common, &name, &label("pad", self.first), self.count_sent, &mut body);
        self.count_sent += 1;
        Ok(body)
    }

    /// Room for the next body with its MAC, so that the body never grows in place: five flags and counts, the swap
    /// of the first message, the halves, a coin with its tag, a level and two MACs.
    fn room(&self, mine: &[Vec<u64>]) -> usize {
        let mut room = 5 + 3 * FIELD + 2 * FIELD + 2 * 32;
        for i in 0..mine.len() {
            room += 8 * mine[i].len();
        }
        if self.levels_sent < LEVELS {
            room += self.level_sizes[self.levels_sent];
        }
        room
    }

    /// The coin and then the level of the next body, each after its flag.
    fn write_proofs(&mut self, body: &mut Vec<u8>) -> Result<(), Abort> {
        self.write_coin(body)?;
        self.write_level(body)
    }

    /// Shows the next coin of the other's proof: the weights' seed once every opening is done, and each later coin
    /// after the level that it follows.
    fn write_coin(&mut self, body: &mut Vec<u8>) -> Result<(), Abort> {
        let i = self.shown;
        let ready = i < LEVELS && if i == 0 { self.done == total(&self.plan) } else { self.peer_levels >= i };
        body.push(ready as u8);
        #[cfg(feature = "cheat")]
        cheat::absent(body, self.lie.coin_flag);
        if ready {
            let value = coin_bytes(&self.peer_coins.at(i + 1))?;
            #[cfg(feature = "cheat")]
            let value = self.lie.coin(i, value);
            body.extend_from_slice(&value);
            put(body, &self.shown_tags[i]);
            self.shown += 1;
        }
        Ok(())
    }

    /// Sends the next level of this signer's proof once its coin has come.
    fn write_level(&mut self, body: &mut Vec<u8>) -> Result<(), Abort> {
        let i = self.levels_sent;
        let ready =
            self.prover.is_some() && self.sent == total(&self.plan) && i < LEVELS && self.own_coins.len() > i;
        body.push(ready as u8);
        #[cfg(feature = "cheat")]
        cheat::absent(body, self.lie.level_flag);
        if ready {
            let coin = match &self.own_coins[i] {
                Coin::Weights(w) => Coin::Weights(*w),
                Coin::Point(p) => Coin::Point(*p),
                Coin::Oracle(_, _) => return Err(Abort::Malformed),
            };
            let mut prover = self.prover.take().ok_or(Abort::Order)?;
            let level = prover.level(coin, &mut self.with_v1, &mut self.with_v2);
            self.prover = Some(prover);
            body.extend_from_slice(&Zeroizing::new(level?));
            self.levels_sent += 1;
        }
        Ok(())
    }

    /// The roundings of the batch's fresh nonces.
    fn fresh_roundings(&self) -> Vec<Vec<u8>> {
        let mut out = Vec::new();
        if self.plan.fresh == 0 {
            return out;
        }
        let mut all = self.roundings();
        for j in 0..self.plan.fresh {
            out.push(all[j].clone());
        }
        all.zeroize();
        out
    }

    /// What the batch prepared, once it is finished. It reads the signer in place, so that a boxed signer is wiped
    /// where it lies.
    pub fn prepared(&self) -> Result<Prepared, Abort> {
        ct::wiped!(16 << 10, {
            if !self.finished() {
                return Err(Abort::Order);
            }
            let values = Zeroizing::new(self.commit.as_ref().ok_or(Abort::Order)?.output().unslice());
            let rounding = self.fresh_roundings();
            let masked = masked_of(&values, self.plan.attempts.len());
            Ok(Prepared { sid: self.sid, plan: self.plan.clone(), rounding, masked, tags: self.tags.clone() })
        })
    }
}

// Wiping, as a best effort. Planes, streams, provers and verifiers wipe themselves.

impl Drop for Coins {
    fn drop(&mut self) {
        self.weights.zeroize();
        self.points.zeroize();
    }
}

impl Drop for Chain {
    fn drop(&mut self) {
        self.salt.zeroize();
        self.digests.zeroize();
    }
}

impl Drop for Deal {
    fn drop(&mut self) {
        self.ka.zeroize();
        self.kb.zeroize();
    }
}

impl Drop for DealerRun {
    fn drop(&mut self) {
        self.levels.zeroize();
    }
}

impl Drop for Prepared {
    fn drop(&mut self) {
        self.rounding.zeroize();
        self.masked.zeroize();
        self.tags.zeroize();
    }
}

impl Drop for Signer {
    fn drop(&mut self) {
        self.common.zeroize();
        self.old_rounding.zeroize();
        self.swap.0.zeroize();
        self.swap.1.zeroize();
        self.last.zeroize();
        self.peer_final.0.zeroize();
        self.peer_final.1.zeroize();
        self.shown_tags.zeroize();
        self.tags.zeroize();
        self.own_keys.0.zeroize();
        self.own_keys.1.zeroize();
        self.transcript.zeroize();
        for i in 0..self.own_coins.len() {
            wipe_coin(&mut self.own_coins[i]);
        }
    }
}

/// Clears a coin as its longest form, since a shorter one may carry other bytes in the part that it leaves unused.
fn wipe_coin(coin: &mut Coin<Gf256>) {
    *coin = Coin::Oracle([0; 64], [0; 64]);
    if let Coin::Oracle(sid, digest) = coin {
        sid.zeroize();
        digest.zeroize();
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_first_coin_of_a_chain_is_the_oracle_which_is_never_shown() {
        let (sid, chain) = ([3u8; 64], [5u8; 128]);
        let first = chain_coin(&sid, &chain[..64]);
        assert!(matches!(first, Coin::Oracle(s, g) if s == sid && g == [5u8; 64]));
        assert_eq!(coin_bytes(&first).err(), Some(Abort::Malformed));
        assert_eq!(last_point(&sid, &chain[..64]).err(), Some(Abort::Malformed));
        // The twin: a longer chain gives a point, which is shown.
        let rho = last_point(&sid, &chain).unwrap();
        let mut input = chain[..64].to_vec();
        let mut head = [0u8; 32];
        hash::coin(&sid, &chain[..64]).squeeze(&mut head);
        input.extend_from_slice(&head);
        input.extend_from_slice(&chain[64..]);
        assert!(rho == Gf256::coin(&mut hash::coin(&sid, &input)));
        assert!(coin_bytes(&chain_coin(&sid, &chain)).is_ok());
    }

    /// Each coin reads the coins before it: rho_2 is drawn from g_0, the head of the weights' stream, g_1, rho_1's
    /// 32 bytes and g_2, recomputed here step by step; leaving rho_1 out of the input gives another point.
    #[test]
    fn each_coin_reads_the_coins_before_it() {
        let sid = [3u8; 64];
        let mut chain = [5u8; 192];
        chain[64] = 6;
        chain[128] = 7;
        let mut input = chain[..64].to_vec();
        let mut head = [0u8; 32];
        hash::coin(&sid, &chain[..64]).squeeze(&mut head);
        input.extend_from_slice(&head);
        input.extend_from_slice(&chain[64..128]);
        let rho1 = Gf256::coin(&mut hash::coin(&sid, &input));
        let mut without = input.clone();
        without.extend_from_slice(&chain[128..]);
        let mut bytes = [0u8; 32];
        rho1.to_bytes(&mut bytes);
        input.extend_from_slice(&bytes);
        input.extend_from_slice(&chain[128..]);
        let rho2 = Gf256::coin(&mut hash::coin(&sid, &input));
        assert!(last_point(&sid, &chain).unwrap() == rho2);
        assert!(last_point(&sid, &chain).unwrap() != Gf256::coin(&mut hash::coin(&sid, &without)));
    }

    /// The bound's test alone (the exchange calls it before it reads a body): the body at the bound is refused,
    /// the one before it is not.
    #[test]
    fn the_bound_on_bodies_refuses_the_body_at_the_bound() {
        assert_eq!(within_bound(MOST_BODIES), Err(Abort::Order));
        assert_eq!(within_bound(MOST_BODIES - 1), Ok(()));
    }

    /// A plan that names one old nonce at two places is refused; the twin with two different old nonces passes.
    #[test]
    fn a_plan_that_names_one_old_nonce_twice_is_refused() {
        let roles = Roles::new(2, 0, 1).unwrap();
        let a = OldNonce { sid: [1; 64], number: 0 };
        let b = OldNonce { sid: [1; 64], number: 1 };
        assert!(!Plan { roles, fresh: 0, old: vec![a, a], attempts: vec![0, 1] }.valid());
        assert!(Plan { roles, fresh: 0, old: vec![a, b], attempts: vec![0, 1] }.valid());
    }

    /// An old nonce whose number is MOST or more is refused; the twin with number MOST - 1 passes.
    #[test]
    fn an_old_nonce_numbered_past_the_bound_is_refused() {
        let roles = Roles::new(2, 0, 1).unwrap();
        let named = |number: u32| Plan {
            roles,
            fresh: 0,
            old: vec![OldNonce { sid: [0; 64], number }],
            attempts: vec![0],
        };
        assert!(!named(MOST as u32).valid());
        assert!(named(MOST as u32 - 1).valid());
    }

    /// A plan with a count near usize::MAX is refused, not summed into an overflow; the twin at the bound passes.
    #[test]
    fn a_plan_with_a_huge_count_is_refused_without_overflow() {
        let roles = Roles::new(2, 0, 1).unwrap();
        let old = vec![OldNonce { sid: [0; 64], number: 0 }];
        assert!(!Plan { roles, fresh: usize::MAX, old, attempts: vec![0] }.valid());
        assert!(
            Plan {
                roles,
                fresh: MOST,
                old: Vec::new(),
                attempts: vec![0; MOST].iter().enumerate().map(|(i, _)| i).collect()
            }
            .valid()
        );
    }

    #[test]
    fn a_length_past_the_end_is_refused_without_overflow_beside_a_twin() {
        let bytes = [1u8, 2, 3, 4];
        for (at, n) in [(1, usize::MAX), (4, usize::MAX - 3), (1, 4), (5, 0)] {
            assert_eq!(take(&bytes, &mut { at }, n).err(), Some(Abort::Malformed), "{n} bytes at {at}");
        }
        let mut at = 1;
        assert!(take(&bytes, &mut at, 3) == Ok(&bytes[1..]) && at == 4 && take(&bytes, &mut at, 0).is_ok());
    }

    /// The degrees that the error of a proof sums: 30 at level 1, and then the values sent at each level.
    fn degrees(proof: Proof, items: usize) -> (usize, usize) {
        let sent = proof::sent(lane_shape(proof, items, items).slots());
        (30 + sent[1..].iter().sum::<usize>(), *sent.iter().max().unwrap())
    }

    /// The security argument states the error of a batch at the largest plan with these sums, and the chance of one
    /// call of the oracle with a degree below 64.
    #[test]
    fn the_degrees_of_the_proofs_at_the_largest_plan_are_those_of_the_security_argument() {
        assert_eq!((degrees(Proof::Dealer, MOST), degrees(Proof::Dealer, 32).0 < 256), ((260, 58), true));
        assert_eq!(degrees(Proof::First, MOST).0, 232);
        assert!(degrees(Proof::First, MOST).1 < 64);
    }

    /// A signer refuses coin i while its level i is not sent. The exchange cannot reach this test once an empty
    /// reply ends the batch, so it is made on the state itself.
    #[test]
    fn a_coin_ahead_of_the_level_that_it_follows_is_refused_beside_a_twin() {
        let roles = Roles::new(2, 0, 1).unwrap();
        let plan =
            Plan { roles, fresh: 0, old: vec![OldNonce { sid: [0; 64], number: 0 }], attempts: vec![0] };
        let (pair, none) = ([[1u8; 32]; 3], [Vec::new(), Vec::new(), Vec::new()]);
        let a = mldsa::sample::expand_a(mldsa::Set::MlDsa65, &[2; 32]);
        let keys = Keys { party: 0, pair: &pair, s1: &none, s2: &none, a: &a, tr: &[3; 64] };
        for sent in [0, 1] {
            let ia = commit_indices(&pair[0], &[4; 64], &a, &plan, None);
            let commit = Shares::first(Side::Commit, &ia, &first_draws(&pair[0], &[4; 64], Side::Commit, 1));
            let mut signer = Signer::new(true, &keys, plan.clone(), [4; 64], Vec::new(), None, commit);
            signer.sent = total(&plan);
            signer.own_coins.push(Coin::Weights([5; 32]));
            signer.levels_sent = sent;
            let mut body = vec![6u8; 32];
            let x = Gf256::from_bytes(&body).unwrap();
            put(&mut body, &signer.own_keys.0.mul(x).add(signer.own_keys.1[1]));
            assert_eq!(signer.read_coin(&body, &mut 0).err(), (sent == 0).then_some(Abort::Order));
        }
    }

    #[test]
    fn equal_reads_every_byte_and_the_length() {
        let a = [1u8, 2, 3, 4];
        assert!(equal(&a, &a) && equal(&[], &[]) && !equal(&a, &a[..3]) && !equal(&a[..3], &a));
        for i in 0..4 {
            let mut b = a;
            b[i] ^= 0x80;
            assert!(!equal(&a, &b), "byte {i}");
        }
    }
}
