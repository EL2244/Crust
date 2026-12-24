//! The recovery data, which hold no secret in the clear, and their check.
use crate::Abort;
use crate::Digest;
use crate::Party;
use crate::describe::Description;
use crate::describe::Terms;
use crate::describe::identity_verify;
use crate::ext::SIGNATURE;
use crate::frame::hk;
use crate::group::Group;
use crate::pack::join;
use crate::params::K2;
use crate::piece::IMAGE;
use crate::sets;
use crate::transcript::ids_len;
use crate::transcript::unpacked;
use crate::wipe::same;
use mldsa::Poly;
use mldsa::verify::reduced;

/// The name of a key.
pub(crate) fn key_name(did: &Digest, view: &Digest, public: &[u8]) -> Digest {
    hk(b"group").part(did).part(view).part(&hk(b"public").part(public).public::<64>()).public()
}
/// The message that party i's identity key signs to certify its box.
pub(crate) fn certified(gid: &Digest, i: Party, boxed: &[u8]) -> Digest {
    hk(b"certify").part(gid).word(i).part(boxed).public()
}
/// The keys of 32 bytes before the seeds in a box: none, or the root and N - 1 pair keys.
pub(crate) fn boxed_keys(terms: &Terms) -> usize {
    if terms.seeded() { 0 } else { usize::from(terms.n) }
}
/// Bytes of the secret in the box of party i.
pub(crate) fn secret_len(terms: &Terms, i: Party) -> usize {
    32 * (boxed_keys(terms) + sets::without(&terms.blocks, i).len())
}
/// Bytes of the public data.
fn public_len(terms: &Terms) -> usize {
    let mut len = 96 + IMAGE * terms.blocks.len();
    for j in 1..terms.n + 1 {
        len += ids_len(terms, j);
    }
    len
}
/// Bytes of all certifications.
fn certified_len(terms: &Terms) -> usize {
    let mut len = 0;
    for j in 1..terms.n + 1 {
        len += secret_len(terms, j) + 64 + SIGNATURE;
    }
    len
}

fn read_ids(terms: &Terms, public: &[u8]) -> Vec<Vec<u8>> {
    let (mut ids, mut at) = (Vec::new(), 96);
    for j in 1..terms.n + 1 {
        let end = at + ids_len(terms, j);
        ids.push(public[at..end].to_vec());
        at = end;
    }
    ids
}
/// The images that end the public data, and whether all values lie below q.
fn read_images(count: usize, public: &[u8]) -> (Vec<Vec<Poly>>, bool) {
    let (mut images, mut fine, first) = (Vec::new(), true, public.len() - IMAGE * count);
    for a in 0..count {
        let image = unpacked(&public[first + IMAGE * a..first + IMAGE * (a + 1)]);
        fine &= reduced(&image, K2);
        images.push(image);
    }
    (images, fine)
}
/// The group of a description, the last view and public data of their length.
pub(crate) fn read(d: &Description, view: &Digest, public: &[u8]) -> Result<Group, Abort> {
    let (mut rho, mut sid) = ([0; 32], [0; 64]);
    rho.copy_from_slice(&public[..32]);
    sid.copy_from_slice(&public[32..96]);
    let (images, fine) = read_images(d.terms.blocks.len(), public);
    if !fine {
        return Err(Abort::Malformed);
    }
    let gid = key_name(&d.did, view, public);
    Group::new(&d.terms, &d.did, &gid, &rho, &sid, read_ids(&d.terms, public), images)
}

/// The checked recovery data: the group, its description and the box of each party.
pub(crate) struct Checked {
    pub g: Group,
    pub description: Description,
    pub boxes: Vec<Vec<u8>>,
}

/// The boxes in the certifications of b, and whether each party signed its own.
fn read_boxes(d: &Description, gid: &Digest, b: &[u8]) -> (Vec<Vec<u8>>, bool) {
    let (mut boxes, mut fine, mut at) = (Vec::new(), true, 0);
    for j in 1..d.terms.n + 1 {
        let end = at + secret_len(&d.terms, j) + 64;
        let (boxed, sig) = (&b[at..end], &b[end..end + SIGNATURE]);
        fine = fine && identity_verify(d.key(j), b"certify", &certified(gid, j, boxed), sig);
        boxes.push(boxed.to_vec());
        at = end + SIGNATURE;
    }
    (boxes, fine)
}

/// Check (V10) on recovery data, which must hold the trusted description. It forms the group only from signed data.
pub(crate) fn check(description: &[u8], data: &[u8]) -> Result<Checked, Abort> {
    let d = Description::read(description)?;
    let head = join(&(description.len() as u32).to_le_bytes(), description);
    if data.len() < head.len() || !same(&data[..head.len()], &head) {
        return Err(Abort::Refused);
    }
    let at = head.len() + 64;
    let end = at + public_len(&d.terms);
    if data.len() != end + certified_len(&d.terms) {
        return Err(Abort::Malformed);
    }
    let mut view = [0; 64];
    view.copy_from_slice(&data[at - 64..at]);
    let (boxes, fine) = read_boxes(&d, &key_name(&d.did, &view, &data[at..end]), &data[end..]);
    if !fine {
        return Err(Abort::Nobody);
    }
    let g = read(&d, &view, &data[at..end])?;
    Ok(Checked { g, description: d, boxes })
}

/// The group of recovery data that hold the trusted description, for a coordinator or a relying party. Several runs on
/// one description can give several keys, so the caller also compares gid with the one in use.
pub fn group(description: &[u8], data: &[u8]) -> Result<Group, Abort> {
    Ok(check(description, data)?.g)
}
