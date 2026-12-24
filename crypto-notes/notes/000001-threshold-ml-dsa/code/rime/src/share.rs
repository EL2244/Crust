//! The box of a party's secrets, its keys of F, and Load, which gives a party its share from the recovery data.
use crate::Abort;
use crate::Digest;
use crate::Key;
use crate::Parties;
use crate::Party;
use crate::arith::Pair;
use crate::arith::add_scaled;
use crate::arith::equal;
use crate::arith::image;
use crate::arith::zero;
use crate::ext;
use crate::frame::ESTIMATE;
use crate::frame::ID;
use crate::frame::h;
use crate::frame::hk;
use crate::frame::pair_number;
use crate::group::Group;
use crate::group::check;
use crate::hash;
use crate::params::Form;
use crate::params::IDENTITY;
use crate::params::Row;
use crate::piece::piece;
use crate::piece::short;
use crate::sample;
use crate::sets;
use crate::transcript::require;
use crate::wipe::Wiped;
use crate::wipe::cut;
use crate::wipe::same;
use crate::wipe::xor;
use gauss::Shape;

/// The secret of party i under its seed, then a mac.
#[inline(never)]
pub(crate) fn close_box(seed: &Key, gid: &Digest, i: Party, secret: &[u8]) -> Vec<u8> {
    let mac = hk(b"mac").part(seed).part(gid).word(i).part(secret).public::<64>();
    let mut out = hk(b"box").part(seed).part(&mac).stream(secret.len()).0.to_vec();
    xor(&mut out, secret);
    out.extend_from_slice(&mac);
    out
}
/// The secret in a box, if its mac holds.
#[inline(never)]
pub(crate) fn open_box(seed: &Key, gid: &Digest, i: Party, boxed: &[u8]) -> Result<Wiped<Vec<u8>>, Abort> {
    let len = boxed.len() - 64;
    let mut secret = hk(b"box").part(seed).part(&boxed[len..]).stream(len);
    xor(&mut secret.0, &boxed[..len]);
    if same(&hk(b"mac").part(seed).part(gid).word(i).part(&secret.0).public::<64>(), &boxed[len..]) {
        Ok(secret)
    } else {
        Err(Abort::Nobody)
    }
}

/// The party's own key of F and, in the open form, the seed of its session key.
pub(crate) fn root_keys(row: &Row, root: &[u8]) -> (Wiped<Key>, Wiped<Key>) {
    let both = h(row, b"root/key").part(root).secret::<64>();
    (cut(&both.0[..], 0), cut(&both.0[..], 32))
}
/// The public identifier of a key of F.
pub(crate) fn key_id(row: &Row, key: &Key, sid: &[u8], i: Party, j: Party) -> Digest {
    let label = h(row, b"id").part(sid).public();
    let mut out = [0; 64];
    out.copy_from_slice(&hash::f(key, ID, pair_number(i, j), 1, &label).0[0][..64]);
    out
}
/// The public identifier of the seed of a piece, where keys come from seeds. It follows the piece's key in one stream.
pub(crate) fn seed_id(row: &Row, seed: &[u8], sid: &[u8], c: Parties) -> Digest {
    let both = h(row, b"piece/key").part(seed).part(sid).word(c).secret::<96>();
    let mut out = [0; 64];
    out.copy_from_slice(&both.0[32..]);
    out
}
/// A party's share of a key, as Load gives it.
pub(crate) struct Share {
    pub i: Party,
    /// The party's own key of F.
    pub key: Wiped<Key>,
    /// The key of F that it shares with each other party. The open form has none.
    pub pairs: Vec<(Party, Wiped<Key>)>,
    /// The seed of its session key, in the open form.
    pub session: Wiped<Key>,
    /// The pieces that it holds, in the order of held.
    pub held: Vec<Parties>,
    pub pieces: Vec<Wiped<Pair>>,
    /// The seeds of the held pieces.
    pub seeds: Wiped<Vec<u8>>,
    /// Its estimates with each party, in the suites with estimates.
    pub estimates: Vec<(Party, Wiped<Pair>)>,
}

/// Adds the pieces with their weights for i in s to x, scaled.
fn add_pieces(row: &Row, i: Party, s: Parties, held: &[Parties], pieces: &[Wiped<Pair>], x: &mut Pair) {
    for m in 0..held.len() {
        add_scaled(row.weight(i, s, held[m]), &pieces[m].0, x);
    }
}
/// The place of the first key of party j, or the length of the list.
fn place_of(pairs: &[(Party, Wiped<Key>)], j: Party) -> usize {
    let mut at = pairs.len();
    for m in 0..pairs.len() {
        if at == pairs.len() && pairs[m].0 == j {
            at = m;
        }
    }
    at
}

impl Share {
    /// The integer share of i in s: the sum of its pieces with their weights, scaled.
    #[inline(never)]
    pub(crate) fn scaled(&self, row: &Row, s: Parties) -> Wiped<Pair> {
        let mut x = zero(&row.level);
        add_pieces(row, self.i, s, &self.held, &self.pieces, &mut x.0);
        x
    }
    /// The share less the weighted estimates, if there are any, which the test and the key check read.
    #[inline(never)]
    pub(crate) fn rest(&self, row: &Row, s: Parties) -> Wiped<Pair> {
        let mut x = self.scaled(row, s);
        if !self.estimates.is_empty() {
            crate::estimate::lessen(row, self, s, &mut x.0);
        }
        x
    }
    /// The key of F that i shares with j.
    pub(crate) fn pair(&self, j: Party) -> &Key {
        &self.pairs[place_of(&self.pairs, j)].1.0
    }
}

/// The least of two dealers, where 0 stands for none.
fn least(a: Party, b: Party) -> Party {
    if a == 0 || (b != 0 && b < a) { b } else { a }
}

/// A share with its held sets and their seeds, and no key or piece yet.
fn unkeyed(row: &Row, i: Party, secret: &[u8]) -> Share {
    Share {
        i,
        key: Wiped::new([0; 32]),
        pairs: Vec::new(),
        session: Wiped::new([0; 32]),
        held: sets::held(row.t, row.n, i),
        pieces: Vec::new(),
        seeds: Wiped::new(secret[32 * row.keys()..].to_vec()),
        estimates: Vec::new(),
    }
}
fn seed_listed(g: &Group, seed: &[u8], c: Parties) -> bool {
    same(&seed_id(&g.row, seed, &g.sid, c), g.seed_id(c))
}
/// The least dealer of a seed whose identifier is not listed, or 0.
fn unlisted_seed(g: &Group, held: &[Parties], seeds: &[u8]) -> Party {
    let mut failed = 0;
    for m in 0..held.len() {
        if !seed_listed(g, &seeds[32 * m..32 * m + 32], held[m]) {
            failed = least(failed, sets::dealer(held[m]));
        }
    }
    failed
}
/// The keys of F where they come from the seeds.
fn seeded_keys(g: &Group, mut share: Share) -> Result<Share, Abort> {
    require(unlisted_seed(g, &share.held, &share.seeds.0))?;
    crate::estimate::keys(g, &mut share);
    Ok(share)
}
/// Whether party i listed the identity of its session key, which only the open form has.
fn session_listed(g: &Group, i: Party, session: &Key) -> bool {
    g.row.form() != Form::Open
        || same(&Wiped::new(ext::identity(session)).0, &g.ids[usize::from(i) - 1][64..64 + IDENTITY])
}
fn own_listed(g: &Group, i: Party, key: &Key) -> bool {
    same(&key_id(&g.row, key, &g.sid, i, i), &g.ids[usize::from(i) - 1][..64])
}
/// The other party number a, from 1, of party i.
fn other(i: Party, a: usize) -> Party {
    if (a as Party) < i { a as Party } else { a as Party + 1 }
}
/// The keys at the places 1 to count - 1 of the secret, each with the party that shares it.
fn pair_keys(i: Party, secret: &[u8], count: usize) -> Vec<(Party, Wiped<Key>)> {
    let mut pairs = Vec::new();
    for a in 1..count {
        pairs.push((other(i, a), cut::<32>(secret, 32 * a)));
    }
    pairs
}
fn pair_listed(g: &Group, i: Party, j: Party, key: &Key) -> bool {
    same(&key_id(&g.row, key, &g.sid, i, j), g.key_id(i, j))
}
/// The least party whose key with i has an identifier that is not listed, or 0.
fn unlisted_pair(g: &Group, i: Party, pairs: &[(Party, Wiped<Key>)]) -> Party {
    let mut failed = 0;
    for m in 0..pairs.len() {
        if !pair_listed(g, i, pairs[m].0, &pairs[m].1.0) {
            failed = least(failed, pairs[m].0);
        }
    }
    failed
}
/// The keys of F where the box holds a root and the pair keys.
fn boxed_keys(g: &Group, secret: &[u8], mut share: Share) -> Result<Share, Abort> {
    let (key, session) = root_keys(&g.row, &secret[..32]);
    if !session_listed(g, share.i, &session.0) || !own_listed(g, share.i, &key.0) {
        return Err(Abort::Nobody);
    }
    share.key = key;
    share.session = session;
    share.pairs = pair_keys(share.i, secret, g.row.keys());
    require(unlisted_pair(g, share.i, &share.pairs))?;
    Ok(share)
}
/// The keys of F in the secret of party i, tested against the listed identifiers.
fn keyed(g: &Group, i: Party, secret: &[u8]) -> Result<Share, Abort> {
    let share = unkeyed(&g.row, i, secret);
    if g.row.suite.seeded() { seeded_keys(g, share) } else { boxed_keys(g, secret, share) }
}
/// The piece of c, or zero if its draw fails, and whether it was drawn.
fn held_piece(g: &Group, seed: &[u8], c: Parties) -> (Wiped<Pair>, bool) {
    match piece(&g.row, &g.piece, seed, &g.sid, c) {
        Some(e) => (e, true),
        None => (zero(&g.row.level), false),
    }
}
/// The held pieces, and the least dealer of a piece whose draw fails, or 0.
fn draw_pieces(g: &Group, held: &[Parties], seeds: &[u8]) -> (Vec<Wiped<Pair>>, Party) {
    let (mut pieces, mut failed) = (Vec::new(), 0);
    for m in 0..held.len() {
        let (e, drawn) = held_piece(g, &seeds[32 * m..32 * m + 32], held[m]);
        if !drawn {
            failed = least(failed, sets::dealer(held[m]));
        }
        pieces.push(e);
    }
    (pieces, failed)
}
fn image_listed(g: &Group, e: &Pair, c: Parties) -> bool {
    equal(&image(&g.a, e).0, g.image(c))
}
/// The least dealer of a piece whose image is not the public one, or 0.
fn wrong_image(g: &Group, held: &[Parties], pieces: &[Wiped<Pair>]) -> Party {
    let mut failed = 0;
    for m in 0..held.len() {
        if !image_listed(g, &pieces[m].0, held[m]) {
            failed = least(failed, sets::dealer(held[m]));
        }
    }
    failed
}
/// The share with its estimates, where the row has such.
fn estimated(g: &Group, mut share: Share) -> Result<Share, Abort> {
    if g.row.estimate[2] != 0 || g.row.estimate[6] != 0 {
        crate::estimate::derive(g, &mut share)?;
    }
    Ok(share)
}
/// Whether the share passes the key check for the signer set s, if s holds its party.
fn short_in(row: &Row, share: &Share, s: Parties) -> bool {
    !sets::has(s, share.i) || short(row, row.at(s, share.i), &share.rest(row, s).0)
}
fn short_in_all(row: &Row, share: &Share, all: &[Parties]) -> bool {
    let mut fine = true;
    for m in 0..all.len() {
        fine &= short_in(row, share, all[m]);
    }
    fine
}

/// Load (V8, V9): the keys and pieces in the secret of party i, tested against the public data, and the key check of
/// its share for each signer set that holds it.
#[inline(never)]
pub(crate) fn load(g: &Group, i: Party, secret: &[u8]) -> Result<Share, Abort> {
    let mut share = keyed(g, i, secret)?;
    let (pieces, failed) = draw_pieces(g, &share.held, &share.seeds.0);
    require(failed)?;
    require(wrong_image(g, &share.held, &pieces))?;
    share.pieces = pieces;
    let share = estimated(g, share)?;
    let short = short_in_all(&g.row, &share, &sets::sets(g.row.n, g.row.t));
    #[cfg(test)]
    let share = Share { seeds: crate::repair::tests::strike(share.seeds), ..share };
    if ct::open(short) { Ok(share) } else { Err(Abort::KeyCheck) }
}

/// The mac with which a box ends.
pub(crate) fn mac_of(boxed: &[u8]) -> Digest {
    let mut out = [0; 64];
    out.copy_from_slice(&boxed[boxed.len() - 64..]);
    out
}
/// Recover: the party of a seed, its group, its share and the mac of its box, from the recovery data.
pub(crate) fn recover(seed: &Key, data: &[u8]) -> Result<(Group, Share, Digest), Abort> {
    let checked = check(data)?;
    let i = checked.description.party_of(seed)?;
    let secret = open_box(seed, &checked.g.gid, i, &checked.boxes[usize::from(i) - 1])?;
    let share = load(&checked.g, i, &secret.0)?;
    let mac = mac_of(&checked.boxes[usize::from(i) - 1]);
    Ok((checked.g, share, mac))
}

/// The seeds of the given pieces out of those that a share holds.
pub(crate) fn seeds_of(share: &Share, list: &[Parties]) -> Wiped<Vec<u8>> {
    let mut out = Wiped::new(Vec::with_capacity(32 * list.len()));
    for m in 0..list.len() {
        let at = sets::index(&share.held, list[m]);
        out.0.extend_from_slice(&share.seeds.0[32 * at..32 * at + 32]);
    }
    out
}

/// An estimate of the pieces that i and j both hold: their sum plus noise, with the key of the pair.
pub(crate) fn noisy_sum(
    g: &Group,
    share: &Share,
    j: Party,
    key: &Key,
    v: &[i64],
) -> Result<Wiped<Pair>, Abort> {
    let level = g.row.level;
    let shape = Shape::new((v[0] as u64, 1), (v[1] as u64, 1), level.l, level.k);
    let label: Digest = h(&g.row, b"estimate").part(&g.sid).public();
    let (mut x, good) = sample::gaussian(&level, &shape, key, ESTIMATE, &label);
    if !ct::open(good) {
        return Err(Abort::Nobody);
    }
    for m in 0..share.held.len() {
        if !sets::has(share.held[m], j) {
            add_scaled(1, &share.pieces[m].0, &mut x.0);
        }
    }
    Ok(x)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_share_must_be_short_in_each_set_that_holds_it() {
        let mut x = crate::once::tests::signers().remove(0);
        assert!(short_in_all(&x.g.row, &x.share, &[3, 2]));
        x.share.pieces[0].0.two[0] = [100; 256];
        assert!(!short_in_all(&x.g.row, &x.share, &[3, 2]));
    }
}
