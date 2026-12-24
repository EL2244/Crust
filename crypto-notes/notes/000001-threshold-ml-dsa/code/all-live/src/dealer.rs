//! The dealer, which stands in for key generation by MPC. It draws all pieces and keys, and encrypts them to the parties.
use crate::Abort;
use crate::Party;
use crate::ext;
use crate::group::HEAD;
use crate::group::KEY;
use crate::hash;
use crate::params::K;
use crate::params::PIECE;
use crate::params::Row;
use crate::piece;
use crate::piece::Pair;
use crate::wipe::Wiped;
use crate::wipe::cut;
use crate::wipe::xor;
use mldsa::Set;
use mldsa::SignedPoly;
use mldsa::encode;
use mldsa::wipe::StackWipe;

/// Bytes of stack that enrol and deal overwrite when they return.
const STACK: usize = 1 << 18;

/// The most draws of one piece. A draw fails its test about once in 500.
const DRAWS: u16 = 32;

/// The encapsulation key of a party's seed, which must reach the dealer unchanged. A seed serves one group.
pub fn enrol(seed: &[u8; 64]) -> Vec<u8> {
    let _wipe = StackWipe::<STACK>;
    enrol_body(seed)
}

#[inline(never)]
fn enrol_body(seed: &[u8; 64]) -> Vec<u8> {
    ext::kem_public(seed)
}

/// The first draw of party i's piece that passes its test.
fn passing(row: &Row, seed: &[u8; 64], i: Party) -> Result<Wiped<Pair>, Abort> {
    let (mut x, mut found, mut count) = (piece::zero(), false, 0);
    while !found && count < DRAWS {
        let next = piece::draw(row, seed, i, count);
        found = piece::passes(row, &next.0);
        x = next;
        count += 1;
    }
    if found { Ok(x) } else { Err(Abort::Nobody) }
}

fn add(x: &[SignedPoly], sum: &mut [SignedPoly]) {
    for p in 0..256 * x.len() {
        sum[p / 256][p % 256] = sum[p / 256][p % 256].wrapping_add(x[p / 256][p % 256]);
    }
}

/// What party i keeps: its piece, then at place j its lasting key if j = i, and else the key of the pair i, j.
fn share(row: &Row, seed: &[u8; 64], i: Party, x: &Pair) -> Wiped<Vec<u8>> {
    let mut out = Wiped::new(vec![0; row.share_len()]);
    piece::put(x, &mut out.0);
    for j in 1..row.n + 1 {
        let (low, high) = if i < j { (i, j) } else { (j, i) };
        let at = PIECE + 32 * usize::from(j - 1);
        out.0[at..at + 32].copy_from_slice(&hash::deal(seed, 2, low, high, 32).0);
    }
    out
}

/// A ciphertext under party i's key, the share under a pad from the shared key, and a tag.
fn parcel(seed: &[u8; 64], i: Party, ek: &[u8], head: &[u8], share: &[u8]) -> Vec<u8> {
    let (mut out, shared) = ext::encaps(ek, &cut(&hash::deal(seed, 3, i, 0, 32).0, 0).0);
    let mut hidden = hash::parcel_pad(&shared.0, share.len());
    xor(&mut hidden.0, share);
    ct::open_slice(&hidden.0);
    out.extend_from_slice(&hidden.0);
    out.extend_from_slice(&ct::open(hash::parcel_tag(&shared.0, i, head, &hidden.0)));
    out
}

/// Whether the key at place j equals a key at an earlier place, so that one seed would hold two places.
fn repeated(keys: &[Vec<u8>], j: usize) -> bool {
    let mut seen = false;
    for m in 0..j {
        seen |= keys[m][..] == keys[j][..];
    }
    seen
}

/// The first party whose encapsulation key fails its check or repeats an earlier one, or 0.
fn invalid(keys: &[Vec<u8>]) -> Party {
    let mut first = 0;
    for j in 0..keys.len() {
        if first == 0 && !(ext::kem_valid(&keys[j]) && !repeated(keys, j)) {
            first = j as Party + 1;
        }
    }
    first
}

/// The head of the record of a key with this matrix seed and this sum of pieces.
fn head(row: &Row, rho: &[u8; 32], sum: &Pair) -> Vec<u8> {
    let mut t = piece::image(&hash::matrix(rho), sum);
    ct::open_slice(&t.0);
    let mut out = vec![0; HEAD];
    out[..3].copy_from_slice(&row.name());
    mldsa::sign::split_public(Set::MlDsa65, rho, &mut t.0, &mut out[3..3 + KEY]);
    for l in 0..K {
        encode::pack_centred(&t.0[l], 4096, 13, &mut out, 3 + KEY + 416 * l);
    }
    out
}

/// Makes a key from 64 fresh bytes, for the parties with these encapsulation keys. It gives the record, which must
/// reach all parties unchanged, and a parcel for each party, which anyone may carry. The dealer then forgets the seed.
pub fn deal(row: &Row, keys: &[Vec<u8>], seed: &[u8; 64]) -> Result<(Vec<u8>, Vec<Vec<u8>>), Abort> {
    let _wipe = StackWipe::<STACK>;
    deal_named(row, keys, seed)
}

/// The deal under the row and the keys, so that the same bytes give another key for another row or list. The deal
/// refuses keys of another count or length, so the parts of this hash need no frame.
#[inline(never)]
fn deal_named(row: &Row, keys: &[Vec<u8>], seed: &[u8; 64]) -> Result<(Vec<u8>, Vec<Vec<u8>>), Abort> {
    deal_body(row, keys, &hash::dealing(seed, &row.name(), keys).0)
}

#[inline(never)]
fn deal_body(row: &Row, keys: &[Vec<u8>], seed: &[u8; 64]) -> Result<(Vec<u8>, Vec<Vec<u8>>), Abort> {
    if keys.len() != row.parties() {
        return Err(Abort::Refused);
    }
    let bad = invalid(keys);
    if bad != 0 {
        // A valid key is refused as a repeat, and either of its two places may have copied the other.
        let repeat = ext::kem_valid(&keys[usize::from(bad) - 1]);
        return Err(if repeat { Abort::Nobody } else { Abort::Party(bad) });
    }
    let (mut sum, mut shares, mut drawn) = (piece::zero(), Vec::new(), true);
    for i in 1..row.n + 1 {
        match passing(row, seed, i) {
            Ok(x) => {
                add(&x.0.one, &mut sum.0.one);
                add(&x.0.two, &mut sum.0.two);
                shares.push(share(row, seed, i, &x.0));
            }
            Err(_) => drawn = false,
        }
    }
    if !drawn {
        return Err(Abort::Nobody);
    }
    let rho = cut::<32>(&hash::deal(seed, 0, 0, 0, 32).0, 0);
    ct::open_slice(&rho.0[..]);
    let head = head(row, &rho.0, &sum.0);
    let (mut record, mut parcels) = (head.clone(), Vec::new());
    for j in 0..shares.len() {
        parcels.push(parcel(seed, j as Party + 1, &keys[j], &head, &shares[j].0));
        record.extend_from_slice(&hash::parcel_digest(&parcels[j]));
    }
    Ok((record, parcels))
}

/// Deal without its wipe, as a control for the test of the stack.
#[cfg(all(test, target_os = "linux"))]
pub(crate) fn deal_unwiped(
    row: &Row,
    keys: &[Vec<u8>],
    seed: &[u8; 64],
) -> Result<(Vec<u8>, Vec<Vec<u8>>), Abort> {
    deal_named(row, keys, seed)
}
