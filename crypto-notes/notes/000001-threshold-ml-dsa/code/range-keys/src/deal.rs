//! One dealing: what the dealer makes, and the test that a receiver, or a judge of its complaint, runs on it.
use crate::shape::{CT_LEN, DEGREE_TESTS, Group, LOT, ONCE_LEN, SEED, Shape};
use crate::share::{add_values, blend, every, lagrange, score, sub_values, weight_count};
use crate::wire::{equal, get_values, packed, put_values};
use crate::{Abort, Digest, ext, label, lot};
use mldsa::Set;
use mldsa::ring::add;
use zeroize::Zeroize;

/// The context of the signature on a header.
pub const DEAL: [u8; 15] = *b"range-keys/deal";

/// A dealer's lots: the values at zero, the digests and the bodies.
pub struct Lots {
    /// The dealt values, then the masks.
    pub values: Vec<u32>,
    /// 64 bytes for each lot.
    pub digests: Vec<u8>,
    /// The bodies, one after the other.
    pub bodies: Vec<u8>,
}

/// Forms all lots. fresh holds a seed for each lot, then the masks.
#[inline(never)]
pub fn form_lots(group: &Group, shape: &Shape, sid: &Digest, dealer: u8, fresh: &[u32]) -> Lots {
    let lots = shape.lots(group);
    let mut values = vec![0; shape.values(group)];
    let mut digests = Vec::new();
    let mut bodies = Vec::new();
    for a in 0..lots {
        values[LOT * a..LOT * a + SEED].copy_from_slice(&fresh[SEED * a..SEED * a + SEED]);
        let digest = lot::form(group, shape, sid, dealer, a, &mut values, a, &mut bodies);
        digests.extend_from_slice(&digest);
    }
    values[LOT * lots..].copy_from_slice(&fresh[SEED * lots..SEED * lots + DEGREE_TESTS]);
    Lots { values, digests, bodies }
}

/// The scores of a holding: for each repeat, its mask plus the weighted sum of all lots.
pub fn scores(points: &[u32], lots: usize, weights: &[u32]) -> Vec<u32> {
    let all = every(lots);
    let mut out = Vec::with_capacity(DEGREE_TESTS);
    for r in 0..DEGREE_TESTS {
        out.push(add(points[LOT * lots + r], score(points, &all, 0, weights, r)));
    }
    out
}

/// The weights of the degree test, from the part of the header before the scores.
pub fn test_weights(group: &Group, shape: &Shape, sid: &Digest, dealer: u8, front: &[u8]) -> Vec<u32> {
    label::weights(&label::core(sid, dealer, front), weight_count(DEGREE_TESTS, shape.lots(group)))
}

/// The points of party l, from the rows at the base of the dealer.
pub fn points_at(group: &Group, dealer: usize, base: &[Vec<u32>], l: usize) -> Vec<u32> {
    blend(base, &lagrange(&group.base(dealer), l as u32), 0, base[0].len())
}

/// Bytes that receiver l gets from dealer i alone: the ciphertext, and the item unless l reads a stream. On a shape
/// that fits, it returns for all numbers.
pub fn parcel_len(group: &Group, shape: &Shape, i: usize, l: usize) -> usize {
    if group.streams(i, l) { CT_LEN } else { CT_LEN + packed(shape.values(group)) }
}

/// The parcel for receiver l.
pub fn parcel(
    group: &Group,
    sid: &Digest,
    dealer: usize,
    base: &[Vec<u32>],
    l: usize,
    ciphertext: &[u8],
    secret: &[u8; 32],
) -> Vec<u8> {
    let mut out = ciphertext.to_vec();
    if !group.streams(dealer, l) {
        let mut item = points_at(group, dealer, base, l);
        let mut stream = label::stream(sid, dealer as u8, l as u8, secret, item.len());
        sub_values(&mut item, &stream);
        stream.zeroize();
        ct::open_slice(&item);
        put_values(&mut out, &item);
    }
    out
}

/// Appends the scores at the base to the front of a header.
pub fn close_header(
    group: &Group,
    shape: &Shape,
    sid: &Digest,
    dealer: u8,
    base: &[Vec<u32>],
    front: &mut Vec<u8>,
) {
    let weights = test_weights(group, shape, sid, dealer, front);
    let mut all = Vec::new();
    for j in 0..base.len() {
        all.extend_from_slice(&scores(&base[j], shape.lots(group), &weights));
    }
    ct::open_slice(&all);
    put_values(front, &all);
}

/// Whether the seal, the list of digests and the parcel of l match the header of dealer i. once is the digest of the
/// dealer's one-time key, and key that of the key of l for this dealer.
pub fn authentic(
    sid: &Digest,
    i: usize,
    l: usize,
    once: &[u8],
    key: &[u8],
    header: &[u8],
    seal: &[u8],
    digests: &[u8],
    parcel: &[u8],
) -> bool {
    let leaf = 128 + 64 * (l - 1);
    equal(&header[..64], &label::digests(digests))
        && equal(&header[leaf..leaf + 64], &label::leaf(key, parcel))
        && sealed(sid, i, once, header, seal)
}

/// Whether the one-time key of dealer i signed this header.
pub fn sealed(sid: &Digest, i: usize, once: &[u8], header: &[u8], seal: &[u8]) -> bool {
    let digest = label::header(sid, i as u8, header);
    equal(once, &label::key(&seal[..ONCE_LEN]))
        && nilas::ext::verify(Set::MlDsa87, &seal[..ONCE_LEN], &DEAL, &digest, &seal[ONCE_LEN..])
}

/// The secret under the key of this seed.
pub fn secret_of(seed: &[u8; 64], parcel: &[u8]) -> [u8; 32] {
    let mut ciphertext = [0; CT_LEN];
    ciphertext.copy_from_slice(&parcel[..CT_LEN]);
    ext::decapsulate(seed, &ciphertext)
}

/// The values at l of the polynomials that the scores in the header fix.
fn claimed(group: &Group, i: usize, l: usize, header: &[u8]) -> Result<Vec<u32>, Abort> {
    let all = get_values(&header[128 + 64 * group.n..], DEGREE_TESTS * (group.f + 1))?;
    let mut rows = Vec::new();
    for j in 0..group.f + 1 {
        rows.push(all[DEGREE_TESTS * j..DEGREE_TESTS * (j + 1)].to_vec());
    }
    Ok(blend(&rows, &lagrange(&group.base(i), l as u32), 0, DEGREE_TESTS))
}

/// Whether two vectors of one length are equal.
pub(crate) fn same_values(a: &[u32], b: &[u32]) -> bool {
    let mut differ = 0;
    for k in 0..a.len() {
        differ |= a[k] ^ b[k];
    }
    ext::open(differ == 0)
}

/// The item in a parcel, or no values for a party that reads a stream.
fn item_in(group: &Group, i: usize, l: usize, parcel: &[u8], count: usize) -> Result<Vec<u32>, Abort> {
    if group.streams(i, l) { Ok(Vec::new()) } else { get_values(&parcel[CT_LEN..], count) }
}

/// The points of l in the dealing of i, if they pass the degree test. Header and parcel have their lengths. All that
/// can be malformed is read before the stream, and a refusal leaves neither points nor scores in a freed block.
pub fn receive(
    group: &Group,
    shape: &Shape,
    sid: &Digest,
    i: usize,
    l: usize,
    header: &[u8],
    parcel: &[u8],
    secret: &[u8; 32],
) -> Result<Vec<u32>, Abort> {
    let count = shape.values(group);
    let expected = claimed(group, i, l, header)?;
    let item = item_in(group, i, l, parcel, count)?;
    let mut points = label::stream(sid, i as u8, l as u8, secret, count);
    if !group.streams(i, l) {
        add_values(&mut points, &item);
    }
    let weights = test_weights(group, shape, sid, i as u8, &header[..128 + 64 * group.n]);
    let mut found = scores(&points, shape.lots(group), &weights);
    let good = same_values(&found, &expected);
    found.zeroize();
    if good {
        Ok(points)
    } else {
        points.zeroize();
        Err(Abort::Dealers)
    }
}
