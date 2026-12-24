//! The public values of honest runs on the lattice engine, as support/counts.rs of moulin-majority prints them.
//! Arguments: standard or lopsided, T, N, the first key, the count of keys and the count of batches for each.
#[path = "../tests/common/mod.rs"]
mod common;
#[path = "../../majority/support/counts.rs"]
mod counts;

use common::lies::watch;
use common::view::{secret, seen};
use common::{LOPSIDED, STANDARD, batch_on, keygen, last_signers, lucky};
use harness::Meter;
use harness::seed::Seeds;
use moulin_unaided::engine::Lattice;
use moulin_unaided::{Crs, Prepare};

fn main() {
    let set = if std::env::args().nth(1).as_deref() == Some("lopsided") { LOPSIDED } else { STANDARD };
    let [t, n, first, keys, batches] = counts::numbers();
    let (t, n, size) = (t as usize, n as usize, counts::ATTEMPTS as u8);
    let calm = || Meter::new(n).with_threaded_parties();
    counts::spread(first, keys, |key| {
        let (mut crs, seeds) = (Crs::new(), Seeds::Run((1 << 32) + key));
        let group = lucky(|k| keygen::<Lattice>(&mut calm(), &mut crs, (t, n), set, seeds, k)).unwrap();
        let (signers, params) = (last_signers(&group), group.committee.params(t).unwrap());
        let s = secret(&group, &signers);
        crs.prepare_batch(&group.committee, &group.key, &signers, size).unwrap();
        let batch = |number| {
            let mut meter = calm();
            let log = watch(&mut meter, |_, _| ());
            let ready = match batch_on::<Lattice>(&mut meter, &crs, &group, &signers, size, seeds, number) {
                Ok(ready) => ready,
                Err(ended) => {
                    assert!(ended.by_chance(), "{ended:?}");
                    return "ended".into();
                }
            };
            let read =
                log.take().into_iter().filter(|(hop, _)| !hop.from_party && hop.party == ready.numbers[0]);
            let bits = counts::range_bits(&Vec::from_iter(read.map(|(_, message)| message)), 1);
            let live = ready.coordinator.left();
            let all = seen(&mut meter, &log, &group, &params, ready);
            assert!(
                all.iter().flatten().all(|seen| seen.exact(&params, &s)),
                "value and verdict are the model's"
            );
            let public = all.iter().map(|x| x.as_ref().map(|x| (x.v, x.response.is_some(), x.signed)));
            counts::line(&bits, &live, &Vec::from_iter(public))
        };
        (0..batches).map(batch).collect()
    });
}
