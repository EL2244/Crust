//! The digest on a party's part of a split. An import refuses damaged bytes and those of another number before it
//! opens anything, since an opening of t on damaged bytes shows the damaged part to the party that lacks the piece.
#[path = "common/handing.rs"]
mod handing;
#[path = "common/links.rs"]
mod links;

use handing::{BODY, closed};
use harness::seed::Seeds;
use links::{Caller, Links};
use mldsa::ring::{add, sub};
use mldsa::{MAX_K, MAX_L, Set};
use nunatak::keygen::{self, DEALT_LEN, Job, Listed, S1_LEN, S2_LEN};
use nunatak::{Abort, hash};

const SEEDS: Seeds = Seeds::Fixed("handing");
/// Where s2 of piece 2 begins in the bytes of party 0.
const HOLE: usize = BODY - 4416;

/// A stock secret key and its split.
fn split() -> (Vec<u8>, Vec<Vec<u8>>) {
    let (mut pk, mut sk) = (vec![0; 1952], vec![0; 4032]);
    assert!(mldsa::keygen(Set::MlDsa65, &SEEDS.get("key", 0, 0), &mut pk, &mut sk));
    let dealt = keygen::split(&sk, &SEEDS.get("split", 0, 0), &Links::unsigned(SEEDS).keys).unwrap();
    (sk, dealt.iter().map(|bytes| bytes.to_vec()).collect())
}

fn import(party: usize, bytes: &[u8]) -> Result<Listed, Abort> {
    Listed::import(
        party,
        bytes,
        &Links::unsigned(SEEDS).keys,
        &SEEDS.get("fresh", party, 0),
        &SEEDS.get("identity", party, 0),
        0,
    )
}

/// The first rounds of an import, and the replies of the last of them.
fn rounds(dealt: &[Vec<u8>], count: usize) -> (Vec<Caller>, Vec<Vec<u8>>) {
    let states = (0..3).map(|i| import(i, &dealt[i]).unwrap()).collect();
    let mut callers = Caller::all(&Links::unsigned(SEEDS), Job::Import, states);
    let (mut inputs, mut replies) = (vec![Vec::new(); 3], Vec::new());
    for step in 0..count {
        (callers, replies) = callers.into_iter().zip(&inputs).map(|(c, m)| c.round(m).unwrap()).unzip();
        inputs = links::relay(Job::Import, step, &replies).unwrap();
    }
    (callers, replies)
}

#[test]
fn an_import_refuses_damaged_bytes_and_those_of_another_number_beside_twins() {
    let (_, dealt) = split();
    for i in 0..3 {
        assert!(dealt[i].len() == DEALT_LEN && dealt[i] == closed(i, &dealt[i]), "the form of the bytes");
        for j in 0..3 {
            assert_eq!(import(j, &dealt[i]).err(), (i != j).then_some(Abort::Malformed), "bytes {i} at {j}");
        }
    }
    // A bit of rho, of each piece and of the digest, and holes of zeros in the pieces and in place of the digest.
    let (first, second) = (1952 + 4416, 1952 + 4416 + 8096);
    for at in [0, 31, first, second - 3, second, BODY - 3, BODY, DEALT_LEN - 1] {
        let mut bytes = dealt[0].clone();
        bytes[at] ^= 1;
        assert_eq!(import(0, &bytes).err(), Some(Abort::Malformed), "byte {at}");
        assert!(import(0, &closed(0, &bytes)).is_ok(), "the digest alone refuses byte {at}");
    }
    for hole in [first..first + 4096, HOLE..BODY, BODY..DEALT_LEN, second..DEALT_LEN] {
        let mut bytes = dealt[0].clone();
        bytes[hole.clone()].fill(0);
        assert_eq!(import(0, &bytes).err(), Some(Abort::Malformed), "hole {hole:?}");
        assert!(import(0, &closed(0, &bytes)).is_ok(), "the digest alone refuses hole {hole:?}");
    }
    assert_eq!(import(0, &dealt[0][..BODY]).err(), Some(Abort::Malformed), "no digest");
    assert_eq!(import(0, &[&dealt[0][..], &[0]].concat()).err(), Some(Abort::Malformed), "a byte more");
}

/// What the digest guards. Party 0 runs on bytes with a hole of 4,416 zeros and a digest that was formed over the hole.
/// Party 2 then reads s2 of the key from party 0's opening, its own bytes and their pair key, and t gives s1 beside it.
#[test]
fn a_hole_under_a_new_digest_gives_a_corrupt_party_the_key() {
    let (sk, mut dealt) = split();
    // Pair keys and sid do not read the dealt bytes, so a whole run shows those that party 2 holds in each run.
    let (callers, replies) = rounds(&dealt, 4);
    let sid = callers[2].sid().unwrap();
    let last = links::relay(Job::Import, 3, &replies).unwrap();
    let own = callers.into_iter().nth(2).unwrap().finish(&last[2]).unwrap();
    dealt[0][HOLE..BODY].fill(0);
    dealt[0] = closed(0, &dealt[0]);
    let reply = rounds(&dealt, 3).1.remove(0);
    let (body, tag) = reply[keygen::length(Job::Import, 2, 0, 1)..].split_at(4416);
    let name = hash::sid(&[&sid[..], tag].concat());
    let mut pad = hash::stream(&own.keys()[1], &name, b"nunatak/keygen-pad", 6);
    let plain: Vec<u8> = body.iter().map(|b| b ^ pad.byte()).collect();
    // t less the opening and A times s1 of its own two pieces is s2 of the key.
    let (mut t1, mut s1, mut image) = ([[0; 256]; MAX_K], [[0; 256]; MAX_L], [[0; 256]; MAX_K]);
    let rho = mldsa::encode::pk_decode(Set::MlDsa65, own.pk(), &mut t1);
    (0..S1_LEN).for_each(|i| s1[i / 256][i % 256] = add(own.s1()[0][i], own.s1()[1][i]));
    mldsa::sample::expand_a(Set::MlDsa65, &rho).times(&s1, &mut image);
    let key = mldsa::encode::sk_decode(Set::MlDsa65, &sk);
    for i in 0..S2_LEN {
        let (p, j) = (i / 256, i % 256);
        let opened = mldsa::encode::unpack(&plain, 736 * p, 23)[j];
        let t = add(t1[p][j] << 13, own.t0()[i]);
        assert_eq!(sub(sub(t, opened), image[p][j]), key.s2[p][j], "value {i} of s2");
    }
}
