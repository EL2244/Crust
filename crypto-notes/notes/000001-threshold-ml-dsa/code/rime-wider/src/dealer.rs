//! The dealer, which stands in for key generation. It draws the seed of every piece, and sends each party the seeds of
//! the pieces that it holds under ML-KEM. The record lists the public key, the fraction phi of the sum of all pieces,
//! which the key leaves out so that it is integral, and the digests of the parcels. A seal after each parcel ties it to
//! the whole record.
use crate::Abort;
use crate::Digest;
use crate::Key;
use crate::Parties;
use crate::Party;
use crate::ext;
use crate::ext::KEM;
use crate::family;
use crate::group;
use crate::group::Group;
use crate::group::record;
use crate::hash;
use crate::keygen::IDENTITY;
use crate::labels;
use crate::params::K;
use crate::params::L;
use crate::params::Row;
use crate::piece;
use crate::piece::Long;
use crate::piece::zero_long;
use crate::sets;
use crate::wipe::Wiped;
use crate::wipe::cut;
use crate::wipe::xor;
use mldsa::Poly;
use mldsa::ring;

/// The first party whose enrolment has another length or an encapsulation key that fails its check, or 0.
fn invalid(keys: &[Vec<u8>]) -> Party {
    let mut first = 0;
    for j in 0..keys.len() {
        if first == 0 && !(keys[j].len() == IDENTITY + KEM && ext::kem_valid(&keys[j][IDENTITY..])) {
            first = j as Party + 1;
        }
    }
    first
}

/// Whether two enrolments have one identity key or one encapsulation key.
fn alike(a: &[u8], b: &[u8]) -> bool {
    a[..IDENTITY] == b[..IDENTITY] || a[IDENTITY..] == b[IDENTITY..]
}

/// Whether two enrolments repeat an identity key or an encapsulation key.
fn repeated(keys: &[Vec<u8>]) -> bool {
    let mut found = false;
    for j in 0..keys.len() {
        for k in 0..j {
            found |= alike(&keys[j], &keys[k]);
        }
    }
    found
}

/// A ciphertext under party i's key, then the seeds and their tag under a pad from the shared key. It also gives this
/// key.
fn parcel(seed: &[u8; 64], i: Party, ek: &[u8], mut seeds: Wiped<Vec<u8>>) -> (Vec<u8>, Wiped<Key>) {
    let (ct, shared) = ext::encaps(ek, &cut(&hash::deal(seed, 3, u64::from(i), 32).0, 0).0);
    let pad = hash::parcel_pad(&shared.0, seeds.0.len());
    xor(&mut seeds.0, &pad.0);
    ct::open_slice(&seeds.0);
    // The whole room, with that of the seal.
    let mut out = Vec::with_capacity(ct.len() + seeds.0.len() + 32);
    out.extend_from_slice(&ct);
    out.extend_from_slice(&seeds.0);
    (out, shared)
}

/// Puts after each parcel its seal on the identifier of the record, under the shared key of the parcel.
fn seal(parcels: &mut [Vec<u8>], shared: &[Wiped<Key>], gid: &Digest) {
    for j in 0..parcels.len() {
        let tag = ct::open(labels::record_tag(&shared[j].0, j as Party + 1, gid));
        parcels[j].extend_from_slice(&tag);
    }
}

/// The digest of the enrolments that a dealer served, which its record carries.
pub(crate) fn origin(enrolments: &[Vec<u8>]) -> Digest {
    let mut all = Vec::new();
    for j in 0..enrolments.len() {
        all.extend_from_slice(&enrolments[j]);
    }
    labels::enrolments(&all)
}

/// Whether each enrolment has its length.
fn whole(enrolments: &[Vec<u8>]) -> bool {
    let mut all = true;
    for j in 0..enrolments.len() {
        all &= enrolments[j].len() == IDENTITY + KEM;
    }
    all
}

/// The group of a dealt record, if it has the row and names the N enrolments that the caller trusts. These tests come
/// before the tables of the group are built.
pub(crate) fn trusted(row: Row, record: &[u8], enrolments: &[Vec<u8>]) -> Result<Group, Abort> {
    if enrolments.len() != row.parties() || !whole(enrolments) {
        return Err(Abort::Refused);
    }
    group::comes_from(&row, record, &origin(enrolments))?;
    Group::read_row(record, row)
}

/// The seeds of count pieces, their sum, and whether all draws are good.
fn pieces(row: &Row, seed: &[u8; 64], salt: &Digest, count: usize) -> (Wiped<Vec<u8>>, Wiped<Long>, bool) {
    let shape = piece::piece_shape(row);
    let (mut total, mut seeds, mut drawn) = (zero_long(), Wiped::new(vec![0u8; 32 * count]), true);
    for m in 0..count {
        seeds.0[32 * m..32 * m + 32].copy_from_slice(&hash::deal(seed, 1, m as u64, 32).0);
        let (x, good) = piece::piece(&shape, &seeds.0[32 * m..32 * m + 32], salt, m);
        drawn &= ct::open(good);
        piece::add_small(&mut total.0, &x.0);
    }
    (seeds, total, drawn)
}

/// The sum of the pieces is key + phi, with phi in [0, 1) on the grid: the numerators of phi, and the key mod q.
fn split(grid: u32, total: &Long) -> (Vec<Poly>, Wiped<Vec<Poly>>) {
    let (mut phi, mut key) = (vec![[0u32; 256]; L + K], Wiped::new(vec![[0u32; 256]; L + K]));
    for l in 0..L + K {
        for j in 0..256 {
            phi[l][j] = (total[l][j] & ((1 << grid) - 1)) as u32;
            key.0[l][j] = ring::reduce_signed(total[l][j] >> grid);
        }
    }
    (phi, key)
}

/// The seeds of the pieces that party i holds, then their tag, which names the record up to its digests.
fn held_by(i: Party, holders: &[Parties], seeds: &[u8], head: &Digest) -> Wiped<Vec<u8>> {
    let mine = sets::holding(holders, sets::one(i));
    let mut held = Wiped::new(vec![0u8; 32 * mine.len() + 64]);
    for a in 0..mine.len() {
        held.0[32 * a..32 * a + 32].copy_from_slice(&seeds[32 * mine[a]..32 * mine[a] + 32]);
    }
    let tag = hash::seeds_tag(head, i, &held.0[..32 * mine.len()]);
    held.0[32 * mine.len()..].copy_from_slice(&tag);
    held
}

/// The digests of the parcels, one after the other.
fn digests(parcels: &[Vec<u8>]) -> Vec<u8> {
    let mut out = Vec::new();
    for j in 0..parcels.len() {
        out.extend_from_slice(&hash::parcel_digest(&parcels[j]));
    }
    out
}

/// Makes a key from 64 fresh bytes, for the parties with these enrolments (keygen::enrol). It gives the record, which must
/// reach all parties unchanged, and a parcel for each party, which anyone may carry. The dealer then forgets the seed.
pub fn deal(row: &Row, keys: &[Vec<u8>], seed: &[u8; 64]) -> Result<(Vec<u8>, Vec<Vec<u8>>), Abort> {
    ct::wiped!(crate::DEEP, {
        if keys.len() != row.parties() {
            return Err(Abort::Refused);
        }
        let bad = invalid(keys);
        if bad != 0 {
            return Err(Abort::Party(bad));
        }
        // Either of two places with one key may have copied the other, so a repeat names nobody.
        if repeated(keys) {
            return Err(Abort::Nobody);
        }
        // Every stream of the dealer hashes its 64 bytes under the row and the enrolments, so that one seed dealt again to
        // another list or row gives another key.
        let origin = origin(keys);
        let dealt = hash::deal_key(seed, &row.digest(), &origin);
        let seed = &dealt.0;
        let holders = family::holders(row);
        let mut salt = [0u8; 64];
        salt.copy_from_slice(&hash::deal(seed, 4, 0, 64).0);
        ct::open_slice(&salt);
        let (seeds, total, drawn) = pieces(row, seed, &salt, holders.len());
        if !drawn {
            return Err(Abort::Nobody);
        }
        let (phi, key) = split(row.grid, &total.0);
        ct::open_slice(&phi);
        let rho = cut::<32>(&hash::deal(seed, 0, 0, 32).0, 0);
        ct::open_slice(&rho.0[..]);
        let t = piece::image(&labels::matrix(&rho.0).0, &key.0);
        ct::open_slice(&t.0);
        let head = hash::head(&record(row, &rho.0, &t.0, &phi, &salt, &origin, &[]));
        let (mut parcels, mut shared) = (Vec::new(), Vec::new());
        for i in 1..row.n + 1 {
            let held = held_by(i, &holders, &seeds.0, &head);
            let (bytes, key) = parcel(seed, i, &keys[usize::from(i) - 1][IDENTITY..], held);
            parcels.push(bytes);
            shared.push(key);
        }
        let made = record(row, &rho.0, &t.0, &phi, &salt, &origin, &digests(&parcels));
        seal(&mut parcels, &shared, &hash::group(&made));
        Ok((made, parcels))
    })
}
