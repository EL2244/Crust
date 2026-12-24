//! The run that ct.sh watches for branches, addresses and divisions that depend on a secret: a key generation on
//! the lattice engine, and then, on the plain engine, which saves time, a resharing, shares and marks read back
//! from their bytes, a batch with its online rounds, a key file and a lopsided key.
#[path = "../tests/common/mod.rs"]
mod common;

use common::{LOPSIDED, STANDARD, batch, keygen, lucky, reshare, sign_key_file, spend};
use harness::Meter;
use harness::seed::Seeds;
use moulin_unaided::engine::{Lattice, Plain};
use moulin_unaided::{Crs, Mark, Share};

fn main() {
    let (mut meter, mut crs, seeds) = (Meter::new(4), Crs::new(), Seeds::Fixed("ct"));
    let old = lucky(|n| keygen::<Lattice>(&mut meter, &mut crs, (2, 2), STANDARD, seeds, n)).expect("a key");
    let mut new = lucky(|n| reshare::<Plain>(&mut meter, &mut crs, &old, &[1, 2], (2, 2), seeds, n))
        .expect("new shares");
    for share in &mut new.shares {
        *share = Share::read(&new.committee, &share.write()).expect("whole bytes");
    }
    for (mark, own) in new.marks.iter_mut().zip(&new.identities) {
        assert!(Mark::read(own, &[0xfe; 99]).is_none());
        *mark = Mark::read(own, &mark.write(own)).expect("the own tag");
    }
    spend::<Plain>(&mut meter, &mut crs, &new, 1, 4, seeds).expect("a signature");
    let mut ready =
        lucky(|n| batch::<Plain>(&mut meter, &mut crs, &new, &[1, 2], 4, seeds, 100 + n)).expect("a batch");
    let left = ready.coordinator.left();
    sign_key_file(&mut meter, &mut ready, &new, &left[..1]).expect("four rounds");
    lucky(|n| keygen::<Plain>(&mut meter, &mut crs, (2, 2), LOPSIDED, seeds, n)).expect("a lopsided key");
}
