//! The box of a party's secrets, and Load, which gives a party its key part from the recovery data.
use super::piece;
use super::record::Made;
use super::record::check;
use crate::Abort;
use crate::Digest;
use crate::Key;
use crate::Party;
use crate::frame::ID;
use crate::frame::h;
use crate::frame::hk;
use crate::frame::hr;
use crate::group::Group;
use crate::hash;
use crate::pieces::words;
use crate::signer::Formed;
use crate::signer::Secret;
use crate::signer::Signer;
use crate::wipe::Wiped;
use crate::wipe::cut;
use crate::wipe::same;
use crate::wipe::xor;
use core::hint::black_box;
use mldsa::Set;
use mldsa::SignedPoly;
use mldsa::encode::pack;

/// The secret of party i under its seed, then a mac.
#[inline(never)]
pub(crate) fn close_box(seed: &Key, gid: &Digest, i: Party, secret: &[u8]) -> Vec<u8> {
    let mac = hk(b"mac").part(seed).part(gid).word(i).part(secret).public::<64>();
    let mut hidden = hk(b"box").part(seed).part(&mac).stream(secret.len());
    xor(&mut hidden.0, secret);
    crate::pack::join(&hidden.0, &mac)
}
/// The secret in a box, if its mac holds.
#[inline(never)]
pub(crate) fn open_box(seed: &Key, gid: &Digest, i: Party, boxed: &[u8]) -> Result<Wiped<Vec<u8>>, Abort> {
    let len = boxed.len() - 64;
    let mut secret = hk(b"box").part(seed).part(&boxed[len..]).stream(len);
    xor(&mut secret.0, &boxed[..len]);
    if same(&hk(b"mac").part(seed).part(gid).word(i).part(&secret.0).secret::<64>().0[..], &boxed[len..]) {
        Ok(secret)
    } else {
        Err(Abort::Fault)
    }
}
/// The party's own key of F.
pub(crate) fn own_key(set: Set, root: &[u8]) -> Wiped<Key> {
    cut(&hr(set, b"root/key").part(root).secret::<64>().0[..], 0)
}
/// The public identifier of a key of F, for the parties i and j.
pub(crate) fn key_id(set: Set, key: &Key, sid: &Digest, i: Party, j: Party) -> Digest {
    let label = hr(set, b"id").part(sid).public();
    let pair = (u32::from(i.min(j)) << 8) + (u32::from(i.max(j)) << 20);
    let (mut block, mut out) = (Wiped::new(vec![[0u8; 136]; 1]), [0; 64]);
    hash::f(key, ID, pair, &label, &mut block.0);
    out.copy_from_slice(&block.0[0][..64]);
    out
}

/// Whether the pair keys in the secret have the identifiers that the public data list, for the other parties from
/// first on and below end.
fn pairs_match(m: &Made, i: Party, secret: &[u8], first: Party, end: Party) -> bool {
    let mut fine = true;
    for l in first..end {
        let place = usize::from(l) - usize::from(l > i);
        let key: Wiped<Key> = cut(secret, 32 * place);
        fine &= same(&key_id(m.g.row.set, &key.0, &m.sid, i, l), m.key_id(i, l));
    }
    fine
}
/// Whether two vectors of one length are equal. Only the verdict shows.
pub(super) fn equal(a: &[SignedPoly], b: &[SignedPoly]) -> bool {
    let mut any = 0;
    for p in 0..256 * a.len() {
        any |= a[p / 256][p % 256] ^ b[p / 256][p % 256];
    }
    ct::open(black_box(any) == 0)
}
/// Draw r of the piece of party i from its seed.
fn drawn(m: &Made, i: Party, seed: &[u8], r: u8) -> Result<Wiped<Vec<SignedPoly>>, Abort> {
    let (row, set) = (&m.g.row, piece::others(m.g.row.t, i));
    let key = piece::piece_key(row, seed, &m.sid, &set);
    match piece::draw(row, &piece::shape(row), &key.0, &m.sid, &set, r) {
        Some(x) => Ok(x),
        None => Err(Abort::Fault),
    }
}
/// The image that the public data list for party i, packed.
fn listed_image(g: &Group, i: Party) -> Vec<u8> {
    let mut out = vec![0; piece::image_len(&g.row)];
    for l in 0..g.row.k2() {
        pack(&g.images[usize::from(i) - 1][l], 23, &mut out, 736 * l);
    }
    out
}
/// Load (V8), on the secret of party i's box. The image does not read the low bits of the piece, so a second draw must
/// be equal. A test on values that the party listed itself fails at a fault alone. The number of the draw may show.
pub(crate) fn load(m: Made, i: Party, secret: &[u8]) -> Result<Signer, Abort> {
    let (set, t) = (m.g.row.set, m.g.row.t);
    let key = own_key(set, &secret[..32]);
    let own = same(&key_id(set, &key.0, &m.sid, i, i), m.key_id(i, i));
    let (seed, r) = (&secret[32 * t..32 * (t + 1)], ct::open(secret[32 * (t + 1)]));
    if !own || !pairs_match(&m, i, secret, i + 1, t as Party + 1) || r >= piece::TRIES {
        return Err(Abort::Fault);
    }
    let x = drawn(&m, i, seed, r)?;
    #[cfg(feature = "trial-rows")]
    let x = super::keygen::units::struck(x);
    let again = drawn(black_box(&m), black_box(i), black_box(seed), black_box(r))?;
    if !equal(&x.0, &again.0) || !same(&piece::image(&m.g.a, &x.0).0, &listed_image(&m.g, i)) {
        return Err(Abort::Fault);
    }
    #[cfg(feature = "trial-rows")]
    let key = super::keygen::units::struck_key(key);
    let twin = own_key(set, black_box(&secret[..32]));
    let (short, seal) = (brief(&m.g, i, &twin.0), held(&m.g, i, &twin.0, &again.0));
    let piece = Piece { key, x, short, seal };
    #[cfg(feature = "trial-rows")]
    let piece = super::keygen::units::spoiled(piece);
    if !piece.paired(&m.g, i) || !piece.holds(&m.g, i) {
        return Err(Abort::Fault);
    }
    if !pairs_match(&m, i, secret, 1, i) {
        return Err(Abort::Nobody);
    }
    Ok(Signer { g: m.g, i, secret: Secret::Fixed(Box::new(piece)) })
}
/// The digest of the name of the key, the number, the own key and the row.
fn brief(g: &Group, i: Party, key: &Key) -> Wiped<Key> {
    h(b"paired").part(&g.gid).word(i).part(key).part(&g.row.record()).secret()
}
/// Held: the digest of the name of the key, the number, the own key and the piece.
fn held(g: &Group, i: Party, key: &Key, x: &[SignedPoly]) -> Wiped<Key> {
    h(b"held").part(&g.gid).word(i).part(key).part(&words(x).0).secret()
}

/// A party's own key of F and its integer piece, with the digests of a second derivation.
pub(crate) struct Piece {
    key: Wiped<Key>,
    x: Wiped<Vec<SignedPoly>>,
    short: Wiped<Key>,
    seal: Wiped<Key>,
}
impl Piece {
    pub(crate) fn own(&self) -> &Key {
        &self.key.0
    }
    #[cfg(feature = "trial-rows")]
    pub(crate) fn reseal(&mut self, g: &Group, i: Party) {
        (self.short, self.seal) = (brief(g, i, &self.key.0), held(g, i, &self.key.0, &self.x.0));
    }
    /// A fault in the own key (0, 1), in the first or last value of the piece (2, 3) or in a kept digest (4, 5).
    #[cfg(feature = "trial-rows")]
    pub(crate) fn spoil(&mut self, which: usize) -> bool {
        match which {
            0 => self.key.0.fill(0),
            1 => self.key.0[31] ^= 1,
            2 => self.x.0[0][0] ^= 1,
            3 => self.x.0.last_mut().expect("a piece")[255] ^= 1,
            4 => self.short.0[31] ^= 1,
            5 => self.seal.0[31] ^= 1,
            _ => return false,
        }
        true
    }
    /// Paired: the short digest comes out as at the load.
    pub(crate) fn paired(&self, g: &Group, i: Party) -> bool {
        same(&brief(g, i, &self.key.0).0[..], &self.short.0[..])
    }
    /// Whether held comes out on memory as the seal.
    fn holds(&self, g: &Group, i: Party) -> bool {
        same(&held(g, i, &self.key.0, &self.x.0).0[..], &self.seal.0[..])
    }
    /// The rest is the piece, and the answering share is the first part of the key part. Both digests must hold.
    pub(crate) fn form(&self, g: &Group, i: Party) -> Result<Formed, Abort> {
        if !self.paired(g, i) || !self.holds(g, i) {
            return Err(Abort::Nobody);
        }
        Ok(self.parts(g))
    }
    fn parts(&self, g: &Group) -> Formed {
        let mut rest = Wiped::new(vec![[0i64; 256]; self.x.0.len()]);
        for p in 0..256 * self.x.0.len() {
            rest.0[p / 256][p % 256] = i64::from(self.x.0[p / 256][p % 256]);
        }
        Formed { rest, answer: piece::key_part(&self.x.0, 0, g.row.l1()) }
    }
}

/// The key of a seed in data that passed Check.
fn opened(seed: &Key, checked: super::record::Checked) -> Result<Signer, Abort> {
    let i = checked.description.party_of(seed)?;
    let secret = open_box(seed, &checked.made.g.gid, i, &checked.boxes[usize::from(i) - 1])?;
    load(checked.made, i, &secret.0)
}
/// The signer, if its row in memory still has the digest in the description once the short digest has read it.
fn named(s: Signer, description: &[u8]) -> Result<Signer, Abort> {
    if same(&s.g.row.digest(), &description[6..70]) { Ok(s) } else { Err(Abort::Fault) }
}
/// Recover: the key of a seed, from recovery data that hold the trusted description. Several runs on one description
/// can give several keys, so the caller also compares gid with the one in use. A refusal after Check is a fault, since
/// the party has certified this box.
pub fn recover(seed: &Key, description: &[u8], data: &[u8]) -> Result<Signer, Abort> {
    ct::wiped!(crate::wipe::DEEP, {
        let checked = check(description, data)?;
        match opened(seed, checked) {
            Ok(s) => named(s, description),
            Err(_) => Err(Abort::Fault),
        }
    })
}
