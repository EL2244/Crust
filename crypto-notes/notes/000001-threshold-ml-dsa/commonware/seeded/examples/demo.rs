//! Four validators on a pair of lists and a toy side half, on a simulated network.

#[path = "../tests/all/common/mod.rs"]
mod common;

use chain_core::{list, vote};
use common::{InTurn, Keys, Marked, network_for, reaches, relay, validator};
use commonware_codec::Encode;
use commonware_consensus::simplex::types::Subject;
use commonware_runtime::{Runner, deterministic};

fn main() {
    deterministic::Runner::seeded(u64::from_be_bytes(harness::seed::fresh())).start(
        |mut context| async move {
            let keys = Keys::new(&mut context, 4);
            let (oracle, relay) = (network_for::<Marked>(&context, &keys.ids).await, relay());
            let mut reporters = Vec::new();
            for (i, id) in keys.ids.iter().enumerate() {
                reporters
                    .push(validator(&context, &oracle, &relay, id, keys.marked(i), InTurn::default()).await);
            }
            assert!(reaches(&context, &reporters[0], 5, 60).await);

            let mut finalizations: Vec<_> = reporters[0].finalizations.lock().values().cloned().collect();
            finalizations.sort_by_key(|(finalization, _)| finalization.proposal.round);
            for (finalization, _) in finalizations {
                // Each signature of the list passes in stock verifiers.
                let subject = Subject::Finalize { proposal: &finalization.proposal };
                let body = vote::body(&chain_scheme::simplex::subject(&subject));
                let bytes = finalization.certificate.main.bytes();
                for (place, signer) in list::signers(4, 3, bytes).unwrap().into_iter().enumerate() {
                    let signed = vote::message(keys.voters.domain(), signer, &body);
                    let key = &keys.voters.committee().members()[signer].key;
                    harness::stock::assert_verifies(key, &[], &signed, list::signature(4, bytes, place));
                }
                println!(
                    "view {}: certificate of {} bytes, side half {}",
                    finalization.proposal.round.view(),
                    finalization.certificate.encode().len(),
                    harness::hex(&finalization.certificate.side.encode()[..6]),
                );
            }
        },
    );
}
