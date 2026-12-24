//! Key generation, key import and their confirmation, with corrupt parties.
#![no_main]

use faest::{EM_128F, FAEST_128F, Scheme, SecretKey, Variant};
use std::sync::{Arc, Mutex, OnceLock};
use tf_fuzz::cheaters::{Plot, coalition};
use tf_fuzz::{Backend, Input, keys};
use tf_mpc::{Abb, Security};
use tf_threshold::{Access, keygen};

/// Backend, parties, threshold and helpers.
const GROUPS: [(&str, usize, usize, usize); 4] =
    [("rep3", 3, 2, 0), ("rep3", 3, 2, 1), ("shamir:seeded", 5, 3, 0), ("shamir:dealt", 4, 2, 1)];

fn run(setting: usize, secret: &SecretKey, plot: &Arc<Plot>) {
    let ((backend, parties, threshold, helpers), import) = (GROUPS[setting % 4], setting / 4 % 2 == 1);
    let (backend, access) = (backend.parse::<Backend>().unwrap(), Access { threshold, helpers });
    let saved: Vec<_> = (0..parties).map(|_| Mutex::new(None)).collect();
    let protocol = |abb: &mut dyn Abb| {
        let (me, public_key) = (abb.net().me(), secret.public_key());
        let key = match import {
            true => keygen::import(abb, access, public_key, 1, (me == 1).then_some(secret))?,
            false => keygen::generate(abb, public_key.scheme, access)?,
        };
        keygen::confirm(abb.net(), saved[me].lock().unwrap().insert(key))
    };
    let start = |net| backend.start(net, Security::Malicious128);
    let (confirmed, opened) = plot.run_in_box(parties, 0, start, protocol);

    let saved: Vec<_> = confirmed.iter().map(|(party, _)| saved[*party].lock().unwrap().take()).collect();
    let shares: Vec<_> = saved.iter().flatten().collect();
    keys::assert_consistent(&shares);
    assert!(!import || shares.iter().all(|key| key.public_key() == secret.public_key()));
    let wrong = import && opened.first().is_some_and(|first| first[1].row_bytes(0) != secret.public_key().y);
    assert!(!wrong || (plot.corrupt.contains(&1) && opened.len() == 1), "went on with a wrong key");
    let confirmed = confirmed.iter().any(|(_, result)| result.is_some());
    assert!(!confirmed || shares.len() == saved.len(), "confirmed before every honest party had its share");
}

libfuzzer_sys::fuzz_target!(|data: &[u8]| {
    static EARLIER: [OnceLock<(SecretKey, Arc<Plot>)>; 16] = [const { OnceLock::new() }; 16];
    let input = &mut Input(data);
    let setting = input.below(16);
    let (_, parties, threshold, _) = GROUPS[setting % 4];
    let (secret, earlier) = EARLIER[setting].get_or_init(|| {
        let params = if setting < 8 { EM_128F } else { FAEST_128F };
        let (secret, plot) =
            (SecretKey::generate(Scheme { params, variant: Variant::Prime }), Plot::rehearsal());
        run(setting, &secret, &plot);
        (secret, plot)
    });
    let corrupt = coalition(input, parties, threshold - 1);
    run(setting, secret, &Plot::read(input, setting, corrupt, earlier));
});

libfuzzer_sys::fuzz_mutator!(|data: &mut [u8], size: usize, most: usize, seed: u32| {
    tf_fuzz::cheaters::redraw(data, seed).unwrap_or_else(|| libfuzzer_sys::fuzzer_mutate(data, size, most))
});
