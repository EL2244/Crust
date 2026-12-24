//! Working copies of the tree over the leaves of a block, for this crate and glaze-lasting-levers.
use crate::common::host::Ask;
use crate::common::play::Play;
use crate::keep::{freed, frees};

/// Whether a block is a list of digests of 48 bytes, each in a place of 64.
pub fn digests(block: &[u8]) -> bool {
    let (places, rest) = block.as_chunks::<64>();
    let full = |x: &[u8; 64]| x[..48].iter().filter(|&&b| b != 0).count() > 40;
    rest.is_empty() && places.iter().all(|x| x[48..] == [0; 16]) && places.iter().any(full)
}

/// On a pool with blocks of three, List and Prove free no such list of up to four places.
pub fn none_stays(mut p: Play) {
    let short = |x: &[u8]| x.len() <= 256 && digests(x);
    assert!(freed(|| vec![[[7u8; 48].as_slice(), &[0; 16]].concat()]).iter().any(|x| short(x)));
    for _ in 0..3 {
        let (replies, mut sent) = (p.close(), Vec::new());
        assert!(!frees(|| sent.push(p.hosts[0].round(&replies[0])), short));
        sent.extend(p.hosts.iter_mut().zip(&replies).skip(1).map(|(h, reply)| h.round(reply)));
        (p.messages, p.round) = (sent.into_iter().map(|x| x.expect("a message")).collect(), p.round + 1);
    }
    p.ready();
    let parts = p.parts();
    let request = p.scored(&parts, 0).prove_request(2, 0);
    assert!(!frees(|| drop(p.one(0, Ask::Prove, &request).expect("a proof")), short));
}
