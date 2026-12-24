//! The three steps of resharing, with corrupt old and new holders.
#![no_main]

use faest::{EM_128F, Scheme, SecretKey, Variant};
use std::sync::{Arc, Mutex, OnceLock};
use tf_core::Gf128;
use tf_fuzz::cheaters::Plot;
use tf_fuzz::{Backend, Input, keys};
use tf_mpc::{Abb, Security};
use tf_threshold::reshare::{self, Terms};
use tf_threshold::{Access, KeyShare, keygen};

struct Move {
    /// Parties, threshold and helpers.
    old: [usize; 3],
    new: [usize; 3],
    /// The old share that each participant offers, if any. The new holders come first.
    offers: &'static [Option<usize>],
}

const MOVES: [Move; 5] = [
    Move { old: [3, 2, 0], new: [3, 2, 0], offers: &[Some(0), Some(1), Some(2)] },
    Move { old: [3, 2, 0], new: [3, 2, 0], offers: &[None, None, None, Some(0), Some(2)] },
    Move { old: [3, 2, 1], new: [5, 3, 0], offers: &[Some(2), None, Some(0), None, None, Some(1)] },
    Move { old: [5, 3, 0], new: [3, 2, 1], offers: &[Some(4), Some(1), None, Some(0), Some(3)] },
    Move { old: [5, 3, 0], new: [5, 3, 0], offers: &[Some(0), Some(1), None, Some(3), Some(4)] },
];
const FINISH: usize = 2;

fn run(Move { new: [holders, threshold, helpers], offers, .. }: &Move, old: &[KeyShare], plot: &Arc<Plot>) {
    let (holders, access) = (*holders, Access { threshold: *threshold, helpers: *helpers });
    let terms = Terms { public_key: *old[0].public_key(), access, holders };
    let handovers: Vec<_> = offers.iter().map(|_| Mutex::new(None)).collect();
    let handed = plot.run(offers.len(), 0, |mut net, _| {
        let offer = offers[net.me()].map(|id| &old[id]);
        let handover = reshare::hand_over(&mut net, &terms, offer);
        handover.map(|handover| *handovers[net.me()].lock().unwrap() = handover).is_ok()
    });
    assert!(!plot.changed().is_empty() || handed.honest.iter().all(|(_, done)| *done));

    let saved: Vec<_> = offers.iter().map(|_| OnceLock::new()).collect();
    let finish = |abb: &mut dyn Abb| {
        let me = abb.net().me();
        let handover = handovers[me].lock().unwrap().take().ok_or(tf_net::Error::Abort("hand-over"))?;
        Ok(drop(saved[me].set(handover.finish(abb)?)))
    };
    let start = |net| Backend::for_committee(holders).start(net, Security::Malicious128);
    let (honest, opened) = plot.run_in_box(holders, FINISH, start, finish);
    let shares: Vec<_> = honest.iter().filter_map(|(party, _)| saved[*party].get()).collect();
    keys::assert_consistent(&shares);
    assert!(shares.iter().all(|key| *key.public_key() == terms.public_key));
    assert!(opened.len() < 2 || opened[0][0].to_elements() == [Gf128::ZERO], "went on after a wrong tag");
    assert!(opened.len() < 2 || opened[1][1].row_bytes(0) == terms.public_key.y, "evaluated a wrong key");

    let confirmed = plot.run(offers.len(), FINISH + 2 * (holders + 3), |mut net, _| {
        let new = saved[net.me()].get();
        reshare::confirm(&mut net, &terms.public_key, holders, new).ok()
    });
    for (_, confirmed) in confirmed.honest {
        let Some(confirmed) = confirmed else {
            assert!(!plot.changed().is_empty());
            continue;
        };
        assert!(shares.len() == honest.len(), "confirmed before every honest holder had its share");
        assert!(confirmed.replaces(&old[0]) && !confirmed.replaces(shares[0]), "confirmed another sharing");
    }
}

libfuzzer_sys::fuzz_target!(|data: &[u8]| {
    static EARLIER: [OnceLock<(Vec<KeyShare>, Arc<Plot>)>; 5] = [const { OnceLock::new() }; 5];
    let input = &mut Input(data);
    let setting = input.below(5);
    let change @ Move { old: [parties, threshold, helpers], new, offers } = &MOVES[setting];
    let (old, earlier) = EARLIER[setting].get_or_init(|| {
        let secret = SecretKey::generate(Scheme { params: EM_128F, variant: Variant::Prime });
        let old =
            keygen::split(&secret, Access { threshold: *threshold, helpers: *helpers }, *parties).unwrap();
        let plot = Plot::rehearsal();
        run(change, &old, &plot);
        (old, plot)
    });
    // Fewer than the threshold are corrupt, in the old group and in the new one.
    let (first, chosen, mut room) =
        (input.below(offers.len()), input.byte() | 1, [threshold - 1, new[1] - 1]);
    let corrupt = (0..offers.len()).filter(|i| chosen >> i & 1 == 1).map(|i| (first + i) % offers.len());
    let corrupt = corrupt.filter(|&party| {
        let needed = [offers[party].is_some(), party < new[0]].map(usize::from);
        let fits = needed[0] <= room[0] && needed[1] <= room[1];
        room = if fits { [room[0] - needed[0], room[1] - needed[1]] } else { room };
        fits
    });
    let corrupt = corrupt.collect();
    run(change, old, &Plot::read(input, setting, corrupt, earlier));
});

libfuzzer_sys::fuzz_mutator!(|data: &mut [u8], size: usize, most: usize, seed: u32| {
    tf_fuzz::cheaters::redraw(data, seed).unwrap_or_else(|| libfuzzer_sys::fuzzer_mutate(data, size, most))
});
