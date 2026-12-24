//! The box of a party's seeds, and Load.
use crate::Abort;
use crate::Digest;
use crate::Party;
use crate::frame::h;
use crate::group::Group;
use crate::pack::digest_at;
use crate::pack::join;
use crate::pieces::describe::Description;
use crate::pieces::describe::HEAD;
use crate::pieces::family;
use crate::pieces::record;
use crate::pieces::shares::Shares;
use crate::signer::Secret;
use crate::signer::Signer;
use crate::wipe::Wiped;
use crate::wipe::same;
use crate::wipe::xor;

/// The mac of a box.
fn mac(seed: &[u8; 64], i: Party, g: &Group, first: &Digest, seeds: &[u8]) -> Wiped<Digest> {
    h(b"mac").part(seed).word(i).part(&g.did).part(&g.gid).part(first).part(seeds).secret()
}
/// The seeds under a pad, then the mac. The box stays secret.
#[inline(never)]
pub(crate) fn close_box(
    seed: &[u8; 64],
    i: Party,
    g: &Group,
    first: &Digest,
    seeds: &[u8],
) -> Wiped<Vec<u8>> {
    let mac = mac(seed, i, g, first, seeds);
    let mut hidden = h(b"box").part(seed).part(&mac.0[..]).stream(seeds.len());
    xor(&mut hidden.0, seeds);
    Wiped::new(join(&hidden.0, &mac.0[..]))
}
/// (V9): the seeds in a box, if its mac holds.
#[inline(never)]
fn open_box(
    seed: &[u8; 64],
    i: Party,
    g: &Group,
    first: &Digest,
    boxed: &[u8],
) -> Result<Wiped<Vec<u8>>, Abort> {
    let len = boxed.len() - 64;
    let mut seeds = h(b"box").part(seed).part(&boxed[len..]).stream(len);
    xor(&mut seeds.0, &boxed[..len]);
    if same(&mac(seed, i, g, first, &seeds.0).0[..], &boxed[len..]) { Ok(seeds) } else { Err(Abort::Fault) }
}

/// Load: the key of a store, from the seed, the trusted description and the N signatures of round 8. It draws all held
/// pieces and own noises. The host starts it, and hands the key to Process::take_up. Several runs on one description
/// can give several keys, so the caller also compares gid with the one in use. A failed test on a secret is a fault,
/// and so is a row in memory that no longer has the digest in the description once the seal has read it.
pub fn load(seed: &[u8; 64], description: &[u8], store: &[u8], signatures: &[u8]) -> Result<Signer, Abort> {
    ct::wiped!(crate::wipe::DEEP, {
        let d = Description::read(description)?;
        let i = d.party_of(seed)?;
        let at = record::record_len(&d.row);
        if store.len() != at + 192 + 32 * family::held(&d.row) {
            return Err(Abort::Malformed);
        }
        let first = digest_at(store, at);
        let g = record::check(&d, &store[..at], &first, signatures)?;
        let seeds = open_box(seed, i, &g, &first, &store[at + 64..store.len() - 64])?;
        #[cfg(feature = "trial-rows")]
        let g = crate::pieces::probe::struck(g);
        let (shares, drawn) = Shares::new(&g, &record::salt(&d.row, store), i, seed, &seeds.0)?;
        if !same(&drawn.0[..], &store[store.len() - 64..]) || !same(&g.row.digest(), &description[4..HEAD]) {
            return Err(Abort::Fault);
        }
        Ok(Signer { g, i, secret: Secret::Pieces(Box::new(shares)) })
    })
}
