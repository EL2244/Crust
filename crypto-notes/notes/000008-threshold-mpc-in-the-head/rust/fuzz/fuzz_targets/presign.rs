//! Presigning with corrupt parties.
#![no_main]

use mqom::{FAST, SecretKey};
use mqom_fuzz::MESSAGE;
use mqom_threshold::{KeyShare, MemoryStore, Order, PartySet, Request, RoundPrice, Rule, round1, round2};
use std::sync::{Arc, OnceLock};
use tf_fuzz::cheaters::{Plot, assert_key_was_checked, coalition};
use tf_fuzz::{Backend, Input};
use tf_mpc::{Abb, Security};

/// Parties, threshold and price of a round.
const SETTINGS: [(usize, usize, RoundPrice); 4] =
    [(3, 2, RoundPrice::ZERO), (3, 2, RoundPrice::LOW), (3, 2, RoundPrice::HIGH), (5, 3, RoundPrice::LOW)];

fn run(setting: usize, keys: &[KeyShare], plot: &Arc<Plot>) {
    let (parties, threshold, round_price) = SETTINGS[setting];
    let (key, stores) = (keys[0].public_key(), Vec::from_iter(keys.iter().map(MemoryStore::new)));
    let request = Request { signers: keys[0].parties(), rule: Rule::External, count: 1, round_price };
    let presign = |abb: &mut dyn Abb| {
        let me = abb.net().me();
        mqom_threshold::presign(abb, &keys[me], &stores[me], &request)
    };
    let start = |net| Backend::for_committee(parties).start(net, Security::Malicious128);
    let (batches, opened) = plot.run_in_box(parties, 0, start, presign);
    assert_key_was_checked(&opened);
    assert!(batches.iter().all(|(i, batch)| stores[*i].unused().unwrap() == usize::from(batch.is_some())));
    let finished: Vec<_> = batches.into_iter().filter_map(|(party, batch)| Some((party, batch?))).collect();
    assert!(finished.iter().all(|(_, batch)| *batch == finished[0].1), "presignatures differ");
    if finished.len() >= threshold {
        let (presignature, quorum) = (&finished[0].1[0], || finished.iter().map(|(party, _)| *party));
        let order = Order {
            sid: presignature.sid(),
            quorum: PartySet::new(quorum().map(|i| i as u8)),
            message: MESSAGE,
        };
        let first: Vec<_> = quorum().map(|i| round1(&keys[i], &stores[i], &order).unwrap()).collect();
        let tickets = presignature.tickets(key, MESSAGE, &first).unwrap();
        let respond = |i: usize| round2(&keys[i], &stores[i], order.sid, MESSAGE, &tickets[i]).unwrap();
        let second: Vec<_> = quorum().map(respond).collect();
        presignature.combine(key, MESSAGE, &tickets[0], &second).expect("honest parties can sign");
    }
}

libfuzzer_sys::fuzz_target!(|data: &[u8]| {
    static EARLIER: [OnceLock<(Vec<KeyShare>, Arc<Plot>)>; 4] = [const { OnceLock::new() }; 4];
    let input = &mut Input(data);
    // Five parties take much longer and are drawn less often.
    let setting = [0, 1, 2, 0, 1, 2, 0, 1, 2, 3][input.below(10)];
    let (parties, threshold, _) = SETTINGS[setting];
    let (keys, earlier) = EARLIER[setting].get_or_init(|| {
        let keys = mqom_threshold::split(&SecretKey::generate(&FAST), threshold, parties).unwrap();
        let plot = Plot::rehearsal();
        run(setting, &keys, &plot);
        (keys, plot)
    });
    let corrupt = coalition(input, parties, threshold - 1);
    run(setting, keys, &Plot::read(input, setting, corrupt, earlier));
});

libfuzzer_sys::fuzz_mutator!(|data: &mut [u8], size: usize, most: usize, seed: u32| {
    tf_fuzz::cheaters::redraw(data, seed).unwrap_or_else(|| libfuzzer_sys::fuzzer_mutate(data, size, most))
});
