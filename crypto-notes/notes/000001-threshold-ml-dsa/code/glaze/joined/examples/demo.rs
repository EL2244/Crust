//! Five signers make a pool on the lattice engine with no dealer of coins and sign once on ML-DSA-87. The key is
//! dealt, its file is made and tested, and a signer that adds to its score gets no answer.
#[allow(dead_code)]
#[path = "../tests/common/mod.rs"]
mod common;

use common::keys::Listed;
use common::run;
use glaze_centred::{Alone, Basis};
use harness::meter::{Meter, Phase};
use harness::seed::{Seeds, fresh};
use moulin_mpc::engine::Lattice;
use std::sync::Arc;

fn main() {
    let key =
        (0..8).find_map(|_| Listed::deal(&[run::SMALL], &fresh(), 1).ok()).expect("a key passes its check");
    let (mut basis, mut group) = (Basis::make(&key.public(), &Alone).expect("a basis"), None);
    let file = basis.file(&ct::open(fresh()), &Alone, |bytes| {
        group = key.group(run::SMALL, bytes, None).ok();
        group.is_some()
    });
    file.expect("a file passes its test");
    let group = Arc::new(group.expect("a group"));
    // By chance an honest session of the engine ends early, under 1% of the time. The second try takes fresh bytes, but
    // it starts the count anew, which a real host must not do.
    let mut meter = Meter::new(5);
    let mut honest = || run::whole::<Lattice>(&mut meter, &group, key.keys(run::SMALL), 3, Seeds::Fresh);
    honest().or_else(|_| honest()).expect("an honest run signs");
    let online = meter.of(Phase::Online);
    println!(
        "5 of 5 signed in {} rounds online, the busiest signer sending {} bytes and receiving {} in them.",
        online.rounds,
        online.sent.iter().max().unwrap_or(&0),
        online.received.iter().max().unwrap_or(&0)
    );
    let keys = key.keys(run::SMALL);
    let dealt = glaze_joined::pool::dealt(&group, &keys, 1, &fresh(), &run::into_window(&group));
    let (ready, pool) = dealt.expect("a pool");
    let mut desk = run::Desk { signers: run::signers(&group, keys, ready), group, pool };
    let refusals = desk.cheated(1 << 33);
    assert_eq!(refusals, [Some(glaze_joined::sign::Abort::Proof); 4]);
    println!("With one score moved by 0.014 nat, the four others refuse its proof and send no response.");
}
