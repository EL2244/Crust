//! Key generation and its confirmation, with corrupt parties.
#![no_main]

use mqom::SecretKey;
use std::sync::{Arc, OnceLock};
use tf_fuzz::cheaters::{Plot, coalition, recover};
use tf_fuzz::{Backend, Input};
use tf_mpc::{Abb, Security};

/// Backend, parties and threshold.
const GROUPS: [(&str, usize, usize); 3] = [("rep3", 3, 2), ("shamir:seeded", 5, 3), ("shamir:dealt", 4, 2)];

fn run(setting: usize, plot: &Arc<Plot>) {
    let ((backend, parties, threshold), params) =
        (GROUPS[setting % 3], [mqom::FAST, mqom::SHORT][setting / 3]);
    let backend: Backend = backend.parse().unwrap();
    let saved: Vec<_> = (0..parties).map(|_| OnceLock::new()).collect();
    let protocol = |abb: &mut dyn Abb| {
        let key = mqom_threshold::generate(abb, &params, threshold)?;
        let key = saved[abb.net().me()].get_or_init(|| key);
        mqom_threshold::confirm(abb.net(), key)
    };
    let (confirmed, _) =
        plot.run_in_box(parties, 0, |net| backend.start(net, Security::Malicious128), protocol);

    let keys: Vec<_> = confirmed.iter().filter_map(|(party, _)| saved[*party].get()).collect();
    let bytes: Vec<_> = keys.iter().map(|key| key.to_bytes()).collect();
    let files: Vec<_> = keys.iter().zip(&bytes).map(|(key, bytes)| (key.me().into(), &bytes[..])).collect();
    // The public key, the name of the group, its size and the threshold come first.
    assert!(bytes.iter().all(|own| own[..98] == bytes[0][..98]), "keys or groups differ");
    if let Some([w1, w2, xi, tag]) = recover(&files, parties, parties, threshold) {
        let solution = [w1.to_bytes(), w2.to_bytes()].as_flattened().try_into().unwrap();
        let secret = SecretKey::new(&params, solution, keys[0].public_key().seed);
        assert!(secret.public_key() == keys[0].public_key(), "the shares hold another key");
        assert!(tag == (xi * xi * xi * xi * xi) ^ (w2 * xi * xi) ^ (w1 * xi), "a wrong tag");
    }
    let some_confirmed = confirmed.iter().any(|(_, result)| result.is_some());
    assert!(
        !some_confirmed || keys.len() == confirmed.len(),
        "confirmed before every honest party had its share"
    );
}

libfuzzer_sys::fuzz_target!(|data: &[u8]| {
    static EARLIER: [OnceLock<Arc<Plot>>; 6] = [const { OnceLock::new() }; 6];
    let input = &mut Input(data);
    let setting = input.below(6);
    let (_, parties, threshold) = GROUPS[setting % 3];
    let earlier = EARLIER[setting].get_or_init(|| {
        let plot = Plot::rehearsal();
        run(setting, &plot);
        plot
    });
    let corrupt = coalition(input, parties, threshold - 1);
    run(setting, &Plot::read(input, setting, corrupt, earlier));
});

libfuzzer_sys::fuzz_mutator!(|data: &mut [u8], size: usize, most: usize, seed: u32| {
    tf_fuzz::cheaters::redraw(data, seed).unwrap_or_else(|| libfuzzer_sys::fuzzer_mutate(data, size, most))
});
