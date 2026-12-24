//! The recovery data, and the group that they fix.
use super::describe::Description;
use super::describe::identity_verify;
use super::piece::image_len;
use super::transcript::ids_len;
use super::transcript::unpacked;
use crate::Abort;
use crate::Digest;
use crate::Party;
use crate::ext::SIGNATURE;
use crate::frame::hk;
use crate::group::Group;
use crate::pack::digest_at;
use crate::pack::join;
use crate::params::Row;
use crate::wipe::same;
use mldsa::Poly;
use mldsa::SignedPoly;
use mldsa::ring;
use mldsa::verify::reduced;

/// A group with the values of its run that a load reads.
pub(crate) struct Made {
    pub g: Box<Group>,
    pub sid: Digest,
    /// The identifiers that each party listed in round 3.
    ids: Vec<Vec<u8>>,
}

/// The name of a key.
pub(crate) fn key_name(pid: &Digest, view: &Digest, public: &[u8]) -> Digest {
    hk(b"group").part(pid).part(view).part(&hk(b"public").part(public).public::<64>()).public()
}
/// The message that party i's identity key signs to certify its box.
pub(crate) fn certified(gid: &Digest, i: Party, boxed: &[u8]) -> Digest {
    hk(b"certify").part(gid).word(i).part(boxed).public()
}
/// Bytes of all identifiers, of the public data and of a box.
fn all_ids_len(t: usize) -> usize {
    32 * t * (t + 1)
}
fn public_len(row: &Row) -> usize {
    96 + all_ids_len(row.t) + image_len(row) * row.t
}
pub(crate) fn box_len(t: usize) -> usize {
    32 * (t + 1) + 1 + 64
}

fn read_ids(public: &[u8], t: Party) -> Vec<Vec<u8>> {
    let (mut ids, mut at) = (Vec::new(), 96);
    for j in 1..t + 1 {
        let end = at + ids_len(t, j);
        ids.push(public[at..end].to_vec());
        at = end;
    }
    ids
}
/// The images by party, which the public data list from party t down, and whether all values lie below q.
fn read_images(public: &[u8], row: &Row) -> (Vec<Vec<Poly>>, bool) {
    let (mut images, mut fine) = (Vec::new(), true);
    for a in 0..row.t {
        let image = unpacked(&public[public.len() - image_len(row) * (a + 1)..], row.k2());
        fine &= reduced(&image, row.k2());
        images.push(image);
    }
    (images, fine)
}
/// The public key and t0 of the sum of the images.
fn public_key(row: &Row, rho: &[u8; 32], images: &[Vec<Poly>]) -> (Vec<u8>, Vec<SignedPoly>) {
    let (mut t, mut pk) = (vec![[0u32; 256]; row.k2()], vec![0; row.set.pk_len()]);
    for a in 0..images.len() {
        for l in 0..t.len() {
            ring::add_assign(&mut t[l], &images[a][l]);
        }
    }
    mldsa::sign::split_public(row.set, rho, &mut t, &mut pk);
    let mut low = Vec::with_capacity(t.len());
    for l in 0..t.len() {
        low.push(ring::centred(&t[l]));
    }
    (pk, low)
}

impl Made {
    /// The group of a description, the last view and public data of their length.
    pub(crate) fn new(d: &Description, view: &Digest, public: &[u8]) -> Result<Self, Abort> {
        let mut rho = [0; 32];
        rho.copy_from_slice(&public[..32]);
        let (images, fine) = read_images(public, &d.row);
        if !fine {
            return Err(Abort::Malformed);
        }
        let (pk, low) = public_key(&d.row, &rho, &images);
        let g = Group::new(&d.row, &d.pid, &key_name(&d.pid, view, public), &pk, low, images)?;
        Ok(Self { g, sid: digest_at(public, 32), ids: read_ids(public, d.t()) })
    }
    /// The identifier that party min(i, j) listed for the key of i and j.
    pub(crate) fn key_id(&self, i: Party, j: Party) -> &[u8] {
        let at = 64 * usize::from(i.max(j) - i.min(j));
        &self.ids[usize::from(i.min(j)) - 1][at..at + 64]
    }
}

/// The checked recovery data: the group, its description and the box of each party.
pub(crate) struct Checked {
    pub made: Made,
    pub description: Description,
    pub boxes: Vec<Vec<u8>>,
}

/// The boxes in the t certifications of b, and whether each party signed its own.
fn read_boxes(d: &Description, gid: &Digest, b: &[u8]) -> (Vec<Vec<u8>>, bool) {
    let (len, mut boxes, mut fine) = (box_len(d.row.t), Vec::new(), true);
    for a in 0..d.row.t {
        let (j, at) = (a as Party + 1, a * (len + SIGNATURE));
        let (boxed, sig) = (&b[at..at + len], &b[at + len..at + len + SIGNATURE]);
        fine = fine && identity_verify(d.key(j), b"certify", &certified(gid, j, boxed), sig);
        boxes.push(boxed.to_vec());
    }
    (boxes, fine)
}

/// Check (V10) on recovery data, which must hold the trusted description.
pub(crate) fn check(description: &[u8], data: &[u8]) -> Result<Checked, Abort> {
    let d = Description::read(description)?;
    let head = join(&(description.len() as u32).to_le_bytes(), description);
    if data.len() < head.len() || !same(&data[..head.len()], &head) {
        return Err(Abort::Refused);
    }
    let (at, t) = (head.len() + 64, d.row.t);
    let end = at + public_len(&d.row);
    if data.len() != end + t * (box_len(t) + SIGNATURE) {
        return Err(Abort::Malformed);
    }
    let made = Made::new(&d, &digest_at(data, at - 64), &data[at..end])?;
    let (boxes, fine) = read_boxes(&d, &made.g.gid, &data[end..]);
    if !fine {
        return Err(Abort::Nobody);
    }
    Ok(Checked { made, description: d, boxes })
}

/// The group of recovery data that hold the trusted description, for a coordinator or a relying party. Several runs on
/// one description can give several keys, so the caller also compares gid with the one in use.
pub fn group(description: &[u8], data: &[u8]) -> Result<Box<Group>, Abort> {
    Ok(check(description, data)?.made.g)
}
