//! The masked coins of the engine, less the masks of the active signers of each block, are coins.
#[allow(dead_code)]
mod common;

use common::{Source, keys};
use glaze_helped::rows::Kind::{Ramp, Teams, Triangle};
use glaze_helped::rows::find;
use glaze_helped::session::Pool;
use glaze_helped::{Layout, names};
use pingo::engine::{Relay, Replies};

/// A coin lies below 256 n_E or in the 256 values from far on, and below 256 with chance one half. A value under the
/// masks of other signers is uniform below 8,192.
#[test]
fn the_engine_masks_each_block_with_its_active_signers() {
    for (kind, stock, n, a) in [(Ramp, false, 5, 3), (Triangle, true, 7, 4), (Teams, false, 25, 6)] {
        let plan = keys::plan(&find(kind, stock, n, a).unwrap());
        let (stores, (set, named)) = (keys::deal(&plan, &[8; 64]).unwrap().0, keys::sets(&plan, 1));
        let (own, layout) = (keys::keys(&stores, &set, &named), Layout { blocks: 12, attempts: 10 });
        let (g, request) = (own[0].group(), names::request(&set, layout, &named));
        let name = |k: &std::sync::Arc<_>| {
            Pool::name(std::sync::Arc::clone(k), &request, layout, &[k.party() as u8; 64])
        };
        let (mut pools, fresh): (Vec<_>, Vec<_>) = own.iter().map(|k| name(k).unwrap()).unzip();
        let pid = pingo::names::pool(&g.kid, &request, &fresh.concat());
        let mut sent: Vec<_> = pools.iter_mut().map(|p| p.start(&fresh.concat()).unwrap()).collect();
        let mut relay = Relay::new(&g.d, &pid, layout);
        let masked = loop {
            match relay.round(&sent).unwrap() {
                Replies::All(m) => sent = pools.iter_mut().map(|p| p.coins(&m).unwrap()).collect(),
                Replies::Last(_, coins) => break coins.masked,
            }
        };
        let (middle, shifted) =
            ((g.d.low + g.d.high) / 2, common::deal_coins(&own, &pid, layout, Source::Middle(0), &[0; 32]));
        let coins: Vec<u16> =
            masked.iter().zip(shifted).map(|(d, m)| (d + 8192 + middle - m) % 8192).collect();
        let fits = |e: &u16| *e < 256 * g.d.row.chain as u16 || (g.d.far..g.d.far + 256).contains(e);
        let low = coins.iter().filter(|&&e| e < 256).count();
        assert!(coins.iter().all(fits) && (40..80).contains(&low), "{kind:?} {low}");
    }
}
