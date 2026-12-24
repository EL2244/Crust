//! What the digests and coins of a proof read.
use super::*;
use crate::lab::{deal, description, distinct};

/// The first verifier holds the digests and not the salt, so it cannot test a guess at the bits or levels.
#[test]
fn a_digest_reads_the_salt_of_its_link_its_number_and_its_bytes() {
    let keys = ["one", "two"].map(|label| deal(&description(Form::Three, 1, 2, 3, 0), label).1);
    let last = |(key, prover, n, byte): (usize, Party, usize, u8)| {
        let mut chain = vec![0; 64 * n];
        digest(&Link::new(&keys[key][0], 2, &[1; 64]), &[1; 64], prover, &[byte], &mut chain);
        chain.split_off(64 * n)
    };
    assert!(distinct(&[(0, 1, 0, 0), (1, 1, 0, 0), (0, 2, 0, 0), (0, 1, 1, 0), (0, 1, 0, 1)].map(last)));
}

#[test]
fn a_coin_reads_all_digests_up_to_its_own_and_no_later_one() {
    let read = |pid: u8, prover, chain: &[u8], n| {
        let mut out = [0; 32];
        coins(&[pid; 64], prover, chain, n).squeeze(&mut out);
        out
    };
    for (n, changed) in (0..6).flat_map(|n| (0..6).map(move |m| (n, m))) {
        let mut chain = [0; CHAIN];
        chain[64 * changed + 63] = 1;
        assert_eq!(read(0, 1, &chain, n) == read(0, 1, &[0; CHAIN], n), changed > n);
    }
    assert!(distinct(&[(0, 1), (1, 1), (0, 2)].map(|x| read(x.0, x.1, &[0; CHAIN], 0))));
}

#[test]
fn a_digest_and_the_streams_of_the_verifiers_are_those_of_the_text() {
    let signers = deal(&description(Form::Three, 1, 2, 3, 0), "text").1;
    let (link, pid, mut chain) = (Link::new(&signers[0], 2, &[1; 64]), [1; 64], vec![0; 128]);
    digest(&link, &pid, 2, b"x", &mut chain);
    let salt: [u8; 32] = link.stream(b"pool/salt").word(2).public();
    let due: Digest = h(Form::Three, b"proof").part(&pid).word(2).word(2).part(&salt).part(b"x").public();
    assert!(chain[128..] == due);
    let read = |mut x: Stream| {
        let mut out = [0; 32];
        x.squeeze(&mut out);
        out
    };
    assert!(read(with_first(&link, 2)) == link.stream(b"pool/first").word(2).public());
    assert!(read(with_second(&link, 2)) == link.stream(b"pool/second").word(2).public());
}

#[test]
fn weights_and_points_come_from_the_coins_of_the_chain() {
    let chain: Vec<u8> = (0..CHAIN).map(|x| x as u8).collect();
    let name: Digest = h(Form::Three, b"coin").part(&[1; 64]).word(2).part(&chain[..64]).public();
    assert!(
        matches!(coin(&[1; 64], 2, &chain, 0), Coin::Oracle(x, first) if x == name && first == chain[..64])
    );
    for n in 1..LEVELS {
        let due = Gf256::coin(&mut coins(&[1; 64], 2, &chain, n));
        assert!(matches!(coin(&[1; 64], 2, &chain, n), Coin::Point(x) if x == due));
    }
}
