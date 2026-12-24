//! The tasks that await labels end with their engine.

use super::*;
use crate::Lists;
use chain_core::list;
use chain_scheme::{List, Plain};
use commonware_consensus::{
    Reporter as _,
    simplex::types::{Activity, Notarization, Proposal},
    types::{Round, View},
};
use commonware_cryptography::{Signer as _, ed25519};
use commonware_parallel::Sequential;
use commonware_runtime::{Runner as _, deterministic, telemetry::metrics::count_running_tasks};

/// The engine holds a clone from before the node left the epoch. Marshal does not run, so each task waits.
#[test]
fn a_late_report_starts_no_task() {
    deterministic::Runner::seeded(0).start(|context| async move {
        let (length, refresh, quiet, extra, form) = (2, 0, 1, 0, 0);
        let (distinct, labelled, max_members, max_items, max_payload) = (false, false, 4, 1, 0);
        let params = Params {
            length,
            refresh,
            quiet,
            extra,
            distinct,
            labelled,
            addressed: false,
            form,
            max_members,
            max_items,
            max_payload,
        };
        let member =
            |i: u8| (ed25519::PrivateKey::from_seed(i.into()).public_key(), public::<Plain>(&[i; 32]));
        let genesis =
            Block::genesis(&params, Members::from_iter_dedup((0..4).map(member)), &[0; 32]).unwrap();
        let cache = CacheRef::new(NZU16!(4096), NZUsize!(64));
        let start = Start::Genesis(Digested::precomputed(genesis.clone(), genesis.digest()));
        let rules = (params, FixedEpocher::new(NZU64!(2)));
        let (_idle, marshal, _) =
            keeper(&context, ("chain", &cache), rules, Verifiers::new(), start, Sequential).await;
        let app = App::<_, Plain, _>::new(Lists, params, 0, Ledger::new());
        let mut parents = Parents::new(context.child("parents"), app, marshal);
        let certified = |view| {
            let mut signed = list::encode_head(4, &[0, 1, 2]).unwrap();
            signed.resize(list::size(4, 3), 0);
            let round = Round::new(Epoch::zero(), View::new(view));
            let proposal = Proposal::new(round, View::zero(), Digest48([1; 48]));
            Activity::Certification(Notarization { proposal, certificate: List::new(signed.into()).unwrap() })
        };
        let running = async || {
            context.sleep(Duration::from_millis(1)).await;
            count_running_tasks(&context, "parents")
        };
        let mut ended = parents.clone();
        let _ = ended.report(certified(1));
        assert_eq!(running().await, 1);
        parents.leave().await;
        assert_eq!(running().await, 0);
        let _ = ended.report(certified(2));
        assert_eq!(running().await, 0);
        let _ = parents.clone().report(certified(2));
        assert_eq!(running().await, 1);
    });
}
