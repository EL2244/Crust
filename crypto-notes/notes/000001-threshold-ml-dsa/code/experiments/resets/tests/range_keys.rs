//! Range keys: each nonce serves any quorum, so one copy beside f corrupt parties lets it meet two messages.
#[path = "../../../range-keys/tests/common/mod.rs"]
mod common;

use harness::seed::Seeds;
use harness::{Meter, stock};
use range_keys::Shape;
use range_keys::coordinator::Outcome;
use range_keys::signer::Signer;
use resets::NEVER;
use resets::algebra::{forge, from_signatures};

type Signers = Vec<Option<Signer>>;

/// Key generation of four parties on fixed seeds. Then all but one are reached with the message. A party that is kept
/// runs on as the process of an earlier branch. It gives the key, the signature and the parties.
fn branch(
    away: usize,
    message: &[u8],
    kept: Option<(usize, Signers)>,
) -> (Vec<u8>, Option<Vec<u8>>, Signers) {
    let (c, mut meter) = (common::committee(4, Seeds::Fixed("resets")), Meter::new(4));
    let mut made = common::keygen(&mut meter, &c, Shape::new(4), 0).unwrap();
    if let Some((i, mut old)) = kept {
        made.signers[i - 1] = old[i - 1].take();
    }
    let absent = made.signers[away - 1].take();
    let sig = match common::attempt(&mut meter, &c, &mut made, message) {
        Ok(Outcome::Signed(sig, _)) => Some(sig),
        _ => None,
    };
    made.signers[away - 1] = absent;
    (made.key.public_key().to_vec(), sig, made.signers)
}

/// Party 4 is corrupt, and party 1 is copied once the key is made. The good parties 2 and 3 each see one message. In
/// the control party 1 runs on, and refuses.
#[test]
fn one_copy_beside_one_corrupt_of_four() {
    let (pk, one, first) = branch(3, b"one", None);
    let two = branch(2, b"two", Some((3, first))).1;
    let f = forge(&pk, &from_signatures(&one.unwrap(), &two.unwrap()).unwrap()).unwrap();
    stock::assert_verifies(&f.pk, b"", NEVER, &f.sig);
    assert!(branch(2, b"two", Some((1, branch(3, b"one", None).2))).1.is_none());
}
