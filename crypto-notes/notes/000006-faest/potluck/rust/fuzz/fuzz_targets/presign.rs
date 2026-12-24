//! Presigning, and signing under a v3 key, with corrupt parties.
#![no_main]

use faest::{EM_128F, Scheme, SecretKey, Variant};
use std::sync::{Arc, OnceLock};
use tf_fuzz::cheaters::{Plot, assert_key_was_checked, coalition};
use tf_fuzz::group::MESSAGE;
use tf_fuzz::{Backend, Input};
use tf_mpc::{Abb, Security};
use tf_threshold::potluck::{self, Order};
use tf_threshold::{KeyShare, MemoryStore, NodeCode, PartySet, Request, RoundPrice, keygen, v3};

/// Parties, threshold, variant, price of a round and form of the tree.
const SETTINGS: [(usize, usize, Variant, RoundPrice, NodeCode); 5] = [
    (3, 2, Variant::Prime, RoundPrice::ZERO, NodeCode::Table),
    (3, 2, Variant::Prime, RoundPrice::LOW, NodeCode::Sketch),
    (3, 2, Variant::Prime, RoundPrice::HIGH, NodeCode::Table),
    (3, 2, Variant::V3, RoundPrice::LOW, NodeCode::Table),
    (5, 3, Variant::Prime, RoundPrice::LOW, NodeCode::Table),
];

fn run(setting: usize, keys: &[KeyShare], plot: &Arc<Plot>) {
    let (parties, threshold, variant, round_price, node_code) = SETTINGS[setting];
    let (key, everyone) = (keys[0].public_key(), keys[0].parties());
    let start = |net| Backend::for_committee(parties).start(net, Security::Malicious128);
    if variant == Variant::V3 {
        let sign = |abb: &mut dyn Abb| {
            let key = &keys[abb.net().me()];
            v3::sign(abb, key, everyone, round_price, MESSAGE)
        };
        let (signatures, opened) = plot.run_in_box(parties, 0, start, sign);
        let signatures: Vec<_> = signatures.into_iter().filter_map(|(_, signature)| signature).collect();
        assert!(signatures.iter().all(|own| *own == signatures[0] && key.verify(MESSAGE, own)));
        return assert_key_was_checked(&opened);
    }
    let stores: Vec<_> = keys.iter().map(MemoryStore::new).collect();
    let request = Request { node_code, round_price, ..Request::new(everyone, everyone, 1) };
    let presign = |abb: &mut dyn Abb| {
        let me = abb.net().me();
        potluck::presign(abb, &keys[me], &stores[me], &request)
    };
    let (batches, opened) = plot.run_in_box(parties, 0, start, presign);
    assert_key_was_checked(&opened);
    assert!(
        batches.iter().all(|(party, batch)| stores[*party].ready().len() == usize::from(batch.is_some()))
    );
    let finished: Vec<_> = batches.into_iter().filter_map(|(party, batch)| Some((party, batch?))).collect();
    assert!(finished.iter().all(|(_, batch)| *batch == finished[0].1), "presignatures differ");
    if finished.len() >= threshold {
        let (presignature, quorum) = (&finished[0].1[0], || finished.iter().map(|(party, _)| *party));
        let order = Order {
            sid: presignature.sid(),
            quorum: PartySet::new(quorum().map(|i| i as u8)),
            message: MESSAGE,
        };
        let first: Vec<_> =
            quorum().map(|i| potluck::round1(&keys[i], &stores[i], &order).unwrap()).collect();
        let tickets = presignature.tickets(key, MESSAGE, &first).unwrap();
        let respond =
            |i: usize| potluck::round2(&keys[i], &stores[i], order.sid, MESSAGE, &tickets[i]).unwrap();
        let second: Vec<_> = quorum().map(respond).collect();
        presignature.combine(key, MESSAGE, &tickets[0], &second).expect("honest parties can sign");
    }
}

libfuzzer_sys::fuzz_target!(|data: &[u8]| {
    static EARLIER: [OnceLock<(Vec<KeyShare>, Arc<Plot>)>; 5] = [const { OnceLock::new() }; 5];
    let input = &mut Input(data);
    // Five parties take much longer and are drawn less often.
    let setting = [0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 4][input.below(13)];
    let (parties, threshold, variant, ..) = SETTINGS[setting];
    let (keys, earlier) = EARLIER[setting].get_or_init(|| {
        let secret = SecretKey::generate(Scheme { params: EM_128F, variant });
        let (keys, plot) = (keygen::split(&secret, threshold, parties).unwrap(), Plot::rehearsal());
        run(setting, &keys, &plot);
        (keys, plot)
    });
    let corrupt = coalition(input, parties, threshold - 1);
    run(setting, keys, &Plot::read(input, setting, corrupt, earlier));
});

libfuzzer_sys::fuzz_mutator!(|data: &mut [u8], size: usize, most: usize, seed: u32| {
    tf_fuzz::cheaters::redraw(data, seed).unwrap_or_else(|| libfuzzer_sys::fuzzer_mutate(data, size, most))
});
