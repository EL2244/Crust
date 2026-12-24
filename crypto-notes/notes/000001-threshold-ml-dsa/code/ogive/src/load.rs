//! The box of a party's secrets, and Load, which gives a party its keys and pieces from the recovery data.
use crate::Abort;
use crate::Digest;
use crate::Key;
use crate::Parties;
use crate::Party;
use crate::describe::Terms;
use crate::frame::ID;
use crate::frame::f;
use crate::frame::h;
use crate::frame::hk;
use crate::frame::pair_number;
use crate::group::Group;
use crate::keycheck::passes;
use crate::pack::join;
use crate::piece::image;
use crate::piece::piece;
use crate::record::boxed_keys;
use crate::record::check;
use crate::sets;
use crate::signer::Signer;
use crate::switch::Rule;
use crate::switch::kept;
use crate::wipe::Wiped;
use crate::wipe::cut;
use crate::wipe::same;
use crate::wipe::xor;
use core::hint::black_box;
use mldsa::Poly;
use rime::parts;
use rime::parts::Vector;

/// The secret of party i under its seed, then a mac.
#[inline(never)]
pub(crate) fn close_box(seed: &Key, gid: &Digest, i: Party, secret: &[u8]) -> Vec<u8> {
    let mac = hk(b"mac").part(seed).part(gid).word(i).part(secret).public::<64>();
    let mut hidden = hk(b"box").part(seed).part(&mac).stream(secret.len());
    xor(&mut hidden.0, secret);
    join(&hidden.0, &mac)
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
        Err(Abort::Nobody)
    }
}
/// The party's own key of F, from its root.
pub(crate) fn root_key(terms: &Terms, root: &[u8]) -> Wiped<Key> {
    h(terms.form, b"root/key").part(root).secret()
}
/// The public identifier of a key of F, for the parties i and j.
pub(crate) fn key_id(terms: &Terms, key: &Key, sid: &Digest, i: Party, j: Party) -> Digest {
    let label = h(terms.form, b"id").part(sid).public();
    *f::<64>(key, ID, pair_number(i, j), &label).0
}
/// The public identifier of the seed of a piece. It follows the piece's key in one stream.
pub(crate) fn seed_id(terms: &Terms, seed: &[u8], sid: &Digest, c: Parties) -> Digest {
    let both = h(terms.form, b"piece/key").part(seed).part(sid).word(c).secret::<96>();
    let mut out = [0; 64];
    out.copy_from_slice(&both.0[32..]);
    out
}

/// Whether the seed of block c has the identifier that its dealer listed.
fn seed_listed(g: &Group, seed: &[u8], c: Parties) -> bool {
    let j = sets::dealer(c);
    let at = 64 * sets::index(&sets::dealt(&g.terms.blocks, j), c);
    same(&seed_id(&g.terms, seed, &g.sid, c), &g.ids[usize::from(j) - 1][at..at + 64])
}
/// Whether the key of i and j has the identifier that the lesser of them listed.
fn key_listed(g: &Group, key: &Key, i: Party, j: Party) -> bool {
    let at = 64 * usize::from(i.max(j) - i.min(j));
    same(&key_id(&g.terms, key, &g.sid, i, j), &g.ids[usize::from(i.min(j)) - 1][at..at + 64])
}
/// Key(i, l): the hash of the held seeds that l holds too.
fn seeded_key(g: &Group, i: Party, l: Party, held: &[Parties], seeds: &[u8]) -> Wiped<Key> {
    let mut x = h(g.terms.form, b"pair").part(&g.sid).word(sets::only(i) | sets::only(l));
    for m in 0..held.len() {
        if !sets::has(held[m], l) {
            x = x.part(&seeds[32 * m..32 * m + 32]);
        }
    }
    x.secret()
}
/// The key with party l in a box that holds the root and then the pair keys.
fn boxed_key(g: &Group, i: Party, l: Party, secret: &[u8]) -> Wiped<Key> {
    if l == i {
        root_key(&g.terms, &secret[..32])
    } else {
        cut(secret, 32 * usize::from(l - u16::from(l > i)))
    }
}
/// The keys of F by party, and whether the identifiers are those of the public data.
fn keys(g: &Group, i: Party, held: &[Parties], secret: &[u8]) -> (Vec<Wiped<Key>>, bool) {
    let (mut out, mut fine) = (Vec::new(), true);
    for l in 1..g.terms.n + 1 {
        if g.terms.seeded() {
            out.push(seeded_key(g, i, l, held, secret));
        } else {
            let key = boxed_key(g, i, l, secret);
            fine &= key_listed(g, &key.0, i, l);
            out.push(key);
        }
    }
    for m in 0..held.len() {
        fine &= !g.terms.seeded() || seed_listed(g, &secret[32 * m..32 * m + 32], held[m]);
    }
    (out, fine)
}
/// Whether two images are equal, with no early exit. The verdict is public.
fn equal(a: &[Poly], b: &[Poly]) -> bool {
    let mut d = 0;
    for l in 0..a.len() {
        for i in 0..256 {
            d |= a[l][i] ^ b[l][i];
        }
    }
    ct::open(black_box(d) == 0)
}
/// The held pieces, and whether each was drawn and has the image that the public data list.
fn pieces(g: &Group, held: &[Parties], seeds: &[u8]) -> (Vec<Vector>, bool) {
    let (mut out, mut fine) = (Vec::new(), true);
    for m in 0..held.len() {
        match piece(&g.terms, &seeds[32 * m..32 * m + 32], &g.sid, held[m]) {
            Some(x) => {
                fine &= equal(&image(&g.a, &x).0, &g.images[sets::index(&g.terms.blocks, held[m])]);
                out.push(x);
            }
            None => fine = false,
        }
    }
    (out, fine)
}
/// Whether both shares of the signer in the set pass the key check, if the set holds it.
fn short_in(s: &Signer, set: Parties) -> bool {
    let mut fine = true;
    for m in 1..s.g.terms.n + 1 {
        if sets::has(set, s.i) && sets::has(set, m) && m != s.i {
            fine &= passes(&s.g.terms.row, &s.triple(set, m));
        }
    }
    fine
}
/// The key check on each share of the signer (V9). Only the result may show.
fn short(s: &Signer) -> bool {
    let row = &s.g.terms.row;
    if !row.three() {
        return parts::key_check(65, row.nb, row.nom, row.tilt, row.off, &s.scaled());
    }
    let (all, mut fine) = (sets::sets(s.g.terms.n, 3), true);
    for a in 0..all.len() {
        fine &= short_in(s, all[a]);
    }
    fine
}

/// Load (V8, V9), on the secret of party i's box.
#[inline(never)]
pub(crate) fn load(g: Group, i: Party, secret: &[u8]) -> Result<Signer, Abort> {
    let held = sets::without(&g.terms.blocks, i);
    let seeds = Wiped::new(secret[32 * boxed_keys(&g.terms)..].to_vec());
    let (keys, listed) = keys(&g, i, &held, secret);
    if !listed && kept(Rule::Identifier) {
        return Err(Abort::Nobody);
    }
    let (pieces, drawn) = pieces(&g, &held, &seeds.0);
    if !drawn {
        return Err(Abort::Nobody);
    }
    let s = Signer { g, i, keys, held, seeds, pieces, _fill: [0; _] };
    if ct::open(short(&s)) { Ok(s) } else { Err(Abort::KeyCheck) }
}

impl Signer {
    /// Recover: the keys and pieces of a seed, from recovery data that hold the trusted description. Several runs on
    /// one description can give several keys, so the caller also compares gid with the one in use.
    pub fn recover(seed: &Key, description: &[u8], data: &[u8]) -> Result<Self, Abort> {
        ct::wiped!(crate::wipe::DEEP, {
            let checked = check(description, data)?;
            let i = checked.description.party_of(seed)?;
            let secret = open_box(seed, &checked.g.gid, i, &checked.boxes[usize::from(i) - 1])?;
            load(checked.g, i, &secret.0)
        })
    }
}

#[cfg(test)]
#[path = "tests/load.rs"]
mod tests;
