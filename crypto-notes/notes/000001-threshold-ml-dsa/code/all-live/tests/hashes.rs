//! Each hash reads all its inputs, a parcel loads only under its own tag, and the pieces of a key differ. The crate
//! does not export its hashes, so this file compiles their source again.
#[allow(dead_code)]
#[path = "../src/hash.rs"]
mod hash;
#[allow(dead_code)]
#[path = "../src/wipe.rs"]
mod wipe;

use all_live::{Abort, Digest, Key, Party, Pieces, Row, Signer};
use harness::seed::fixed;
use mldsa::Xof;

/// Bytes of a ciphertext of ML-KEM-1024, and of a packed piece.
const KEM: usize = 1568;
const PIECE: usize = 1408;

#[test]
fn same_reads_each_bit() {
    let a: Vec<u8> = (0..65).collect();
    assert!(wipe::same(&a, &a.clone()) && wipe::same(&[], &[]));
    for bit in 0..8 * a.len() {
        let mut b = a.clone();
        b[bit / 8] ^= 1 << (bit % 8);
        assert!(!wipe::same(&a, &b), "bit {bit}");
    }
}

/// The first bit of an input whose change moves under a quarter of the first 256 bits of f, as the place of the input
/// and of the bit in it.
fn unread(lengths: &[usize], f: impl Fn(&[Vec<u8>]) -> Vec<u8>) -> Option<(usize, usize)> {
    let input = |m: usize| fixed::<80>("input", m as u64)[..lengths[m]].to_vec();
    let inputs: Vec<Vec<u8>> = (0..lengths.len()).map(input).collect();
    let first = f(&inputs);
    let moved = |m: usize, bit: usize| {
        let mut other = inputs.clone();
        other[m][bit / 8] ^= 1 << (bit % 8);
        f(&other)[..32].iter().zip(&first).map(|(a, b)| (a ^ b).count_ones()).sum::<u32>()
    };
    let mut bits = (0..lengths.len()).flat_map(|m| (0..8 * lengths[m]).map(move |bit| (m, bit)));
    bits.find(|&(m, bit)| moved(m, bit) < 64)
}

fn array<const N: usize>(b: &[u8]) -> [u8; N] {
    b.try_into().unwrap()
}

fn number(b: &[u8]) -> u16 {
    u16::from_le_bytes(array(b))
}

#[test]
fn each_hash_reads_each_bit_of_its_inputs() {
    type Call = fn(&[Vec<u8>]) -> Vec<u8>;
    let calls: [(&str, &[usize], Call); 17] = [
        ("h", &[70, 9], |a| hash::h(&a[0], &a[1]).to_vec()),
        ("deal", &[64, 1, 2, 2], |a| {
            hash::deal(&array(&a[0]), a[1][0], number(&a[2]), number(&a[3]), 32).0.to_vec()
        }),
        ("dealing", &[64, 3, 40, 40], |a| hash::dealing(&array(&a[0]), &array(&a[1]), &a[2..]).0.to_vec()),
        ("parcel_pad", &[32], |a| hash::parcel_pad(&array(&a[0]), 32).0.to_vec()),
        ("parcel_tag", &[32, 2, 80, 80], |a| {
            hash::parcel_tag(&array(&a[0]), number(&a[1]), &a[2], &a[3]).to_vec()
        }),
        ("parcel_digest", &[80], |a| hash::parcel_digest(&a[0]).to_vec()),
        ("group", &[80], |a| hash::group(&a[0]).to_vec()),
        ("token", &[64, 2, 32, 48], |a| {
            hash::token(&array(&a[0]), number(&a[1]), &array(&a[2]), &array(&a[3])).0.to_vec()
        }),
        ("nonce", &[64, 2], |a| hash::nonce(&array(&a[0]), number(&a[1]), 1).0.concat()),
        ("seed", &[64], |a| hash::seed(&array(&a[0])).0.to_vec()),
        ("commit", &[64, 2, 48], |a| hash::commit(&array(&a[0]), number(&a[1]), &a[2]).to_vec()),
        ("commit_pad", &[64, 2, 48, 2], |a| {
            hash::commit_pad(&array(&a[0]), number(&a[1]), &a[2], number(&a[3]), 32).0.to_vec()
        }),
        ("session", &[64, 64, 80, 80], |a| {
            hash::session(&array(&a[0]), &array(&a[1]), &a[2], &a[3]).to_vec()
        }),
        ("label", &[64, 80], |a| hash::label(&array(&a[0]), &a[1]).to_vec()),
        ("pad", &[64, 64, 2], |a| hash::pad(&array(&a[0]), &array(&a[1]), number(&a[2]), 1).0.concat()),
        ("coins", &[64, 64], |a| hash::coins(&array(&a[0]), &array(&a[1]), 32).0.to_vec()),
        ("mask", &[32, 64, 2], |a| hash::mask(&a[0], &array(&a[1]), number(&a[2]), 32).0.to_vec()),
    ];
    for (name, lengths, call) in calls {
        assert_eq!(unread(lengths, call), None, "{name}");
    }
    // The controls: a hash that drops the last byte of an input, and a seed that is a part of the token.
    assert_eq!(unread(&[32, 8], |a| hash::h(&a[0], &a[1][..7]).to_vec()), Some((1, 56)));
    assert_eq!(unread(&[64], |a| a[0][..48].to_vec()), Some((0, 0)));
}

/// The seeds of the parties, the record and the parcels of one key.
struct Dealt {
    seeds: Vec<[u8; 64]>,
    record: Vec<u8>,
    parcels: Vec<Vec<u8>>,
}

fn dealt(kind: Pieces, t: u16, n: u16) -> Dealt {
    let seeds: Vec<[u8; 64]> = (0..n).map(|i| fixed("party", i.into())).collect();
    let keys: Vec<Vec<u8>> = seeds.iter().map(all_live::enrol).collect();
    let (record, parcels) =
        all_live::deal(&Row::find(kind, t, n).unwrap(), &keys, &fixed("dealer", 0)).unwrap();
    Dealt { seeds, record, parcels }
}

impl Dealt {
    fn head(&self) -> &[u8] {
        &self.record[..self.record.len() - 32 * self.seeds.len()]
    }
    fn shared(&self, i: usize) -> Key {
        *kem::decapsulate(kem::Set::MlKem1024, &self.seeds[i - 1], &self.parcels[i - 1][..KEM]).unwrap()
    }
    fn hidden(&self, i: usize) -> &[u8] {
        &self.parcels[i - 1][KEM..self.parcels[i - 1].len() - 64]
    }
    fn tag(&self, i: usize) -> Key {
        array(&self.parcels[i - 1][self.parcels[i - 1].len() - 64..self.parcels[i - 1].len() - 32])
    }
    /// What the parcel of party i hides: the piece, then a key of 32 bytes for each party.
    fn share(&self, i: usize) -> Vec<u8> {
        let mut share = hash::parcel_pad(&self.shared(i), self.hidden(i).len()).0.to_vec();
        wipe::xor(&mut share, self.hidden(i));
        share
    }
    /// Loads party i from its ciphertext with this hidden part and tag, under a record with this head that lists them,
    /// and with a true tag on this record.
    fn load(&self, i: usize, head: &[u8], hidden: &[u8], tag: &Key) -> Option<Abort> {
        let parcel = [&self.parcels[i - 1][..KEM], hidden, tag].concat();
        let (mut record, at) = ([head, &self.record[head.len()..]].concat(), head.len() + 32 * (i - 1));
        record[at..at + 32].copy_from_slice(&hash::parcel_digest(&parcel));
        let lasting = &self.share(i)[PIECE + 32 * (i - 1)..PIECE + 32 * i];
        let last = Xof::labelled(b"all-live/record-tag").with(lasting);
        let last = last.with(&(i as Party).to_le_bytes()).with(&hash::group(&record)).digest32();
        Signer::load(&self.seeds[i - 1], i as Party, &record, &[&parcel[..], &last].concat()).err()
    }
}

#[test]
fn a_changed_parcel_needs_a_whole_tag_under_the_shared_key() {
    let d = dealt(Pieces::Stock, 3, 5);
    // The change lies in the key of a pair, so that the piece still passes its test.
    let mut hidden = d.hidden(2).to_vec();
    *hidden.last_mut().unwrap() ^= 1;
    let tag = |key: &Key| hash::parcel_tag(key, 2, d.head(), &hidden);
    assert_eq!(d.load(2, d.head(), &hidden, &tag(&d.shared(1))), Some(Abort::Nobody));
    for at in 0..32 {
        let mut near = tag(&d.shared(2));
        near[at] ^= 1;
        assert_eq!(d.load(2, d.head(), &hidden, &near), Some(Abort::Nobody), "byte {at}");
    }
    // The control: the holder of the shared key makes a tag that passes.
    assert_eq!(d.load(2, d.head(), &hidden, &tag(&d.shared(2))), None);
}

#[test]
fn a_record_that_names_another_row_opens_no_parcel() {
    let d = dealt(Pieces::Narrow, 5, 9);
    let renamed = [&[2, 5, 9], &d.head()[3..]].concat();
    for i in 1..10 {
        assert_eq!(d.load(i, &renamed, d.hidden(i), &d.tag(i)), Some(Abort::Nobody), "party {i}");
        // The controls: the true name opens the parcel, and the piece passes the test of the other row.
        assert_eq!(d.load(i, d.head(), d.hidden(i), &d.tag(i)), None);
        let tag = hash::parcel_tag(&d.shared(i), i as Party, &renamed, d.hidden(i));
        assert_eq!(d.load(i, &renamed, d.hidden(i), &tag), None);
    }
}

#[test]
fn the_seed_of_a_commit_is_a_hash_of_the_token() {
    let d = dealt(Pieces::Stock, 3, 5);
    let (gid, fresh) = (hash::group(&d.record), fixed("fresh", 0));
    let sent =
        Signer::load(&d.seeds[1], 2, &d.record, &d.parcels[1]).unwrap().commit(&[0; 32], &fresh).unwrap().1;
    let token = hash::token(&gid, 2, &array(&d.share(2)[PIECE + 32..PIECE + 64]), &fresh);
    assert_eq!(sent[64..128], hash::commit(&gid, 2, &hash::seed(&token.0).0[..]));
    // The control: Reveal opens the seed, which must be no part of the token.
    assert_ne!(sent[64..128], hash::commit(&gid, 2, &token.0[..48]));
}

#[test]
fn the_pieces_of_a_key_differ() {
    for (kind, t, n) in [(Pieces::Narrow, 5, 9), (Pieces::Stock, 3, 5)] {
        let d = dealt(kind, t, n);
        let piece = |i: usize| -> Vec<i8> {
            d.share(i)[..PIECE].iter().flat_map(|b| [b & 15, b >> 4]).map(|x| x as i8 - 7).collect()
        };
        let pieces: Vec<Vec<i8>> = (1..=n.into()).map(piece).collect();
        // The places at which neither piece is zero, and those among them at which the two agree.
        let common = |a: &[i8], b: &[i8]| {
            let both = || a.iter().zip(b).filter(|(x, y)| **x != 0 && **y != 0);
            (both().count(), both().filter(|(x, y)| x == y).count())
        };
        for (j, a) in pieces.iter().enumerate() {
            // The control: the values are those of a piece, and not noise.
            assert!(a.iter().all(|x| x.abs() <= 4));
            // Independent draws agree at about a fifth (narrow) or an eighth (stock) of such places.
            for b in &pieces[..j] {
                let (both, equal) = common(a, b);
                assert!(both > 300 && 3 * equal < both, "{kind:?}: {equal} of {both}");
            }
        }
    }
}
