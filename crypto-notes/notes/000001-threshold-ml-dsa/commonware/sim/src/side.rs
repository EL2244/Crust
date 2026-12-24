//! The threshold signer beside consensus, as a service of a validator.
use crate::{
    fabric::Fabric,
    lattice::Chosen,
    node::{Beside, Service},
    probe::{OnFinal, Probe},
};
use chain_core::Digest;
use chain_scheme::{Digest48, Party};
use chain_side::{
    Config, Out, Scheme, actor::Actor, moulin::MoulinRoot, nilas::Setup, signer::Root, wire::Form,
};
use commonware_actor::Feedback;
use commonware_consensus::Reporter;
use commonware_cryptography::ed25519::PublicKey;
use commonware_runtime::{Clock, Spawner, Supervisor};
use commonware_utils::{NZU32, NZUsize, sync::Mutex};
use rand::Rng;
use std::{
    collections::{BTreeMap, VecDeque},
    sync::{Arc, atomic::Ordering::Relaxed},
    time::Duration,
};

/// Notes the time at which each signature is known and, beside a root, counts the cards.
#[derive(Clone)]
struct Signed(Arc<Probe>, Arc<Fabric>, bool);

impl Reporter for Signed {
    type Activity = Out;

    fn report(&mut self, out: Out) -> Feedback {
        if let Out::Signed { height, .. } = out {
            self.0.served.lock().push((height, self.1.now() + crate::cpu::so_far()));
        } else if let Out::Card { form: Form::Rooted, .. } = out {
            self.0.rooted.fetch_add(1, Relaxed);
        } else if let Out::Card { form: Form::Vouched, .. } = out {
            self.0.vouched.fetch_add(u64::from(self.2), Relaxed);
        }
        Feedback::Ok
    }
}

/// What the signers beside a root share for their launch.
#[derive(Clone, Default)]
pub struct Launch(Arc<Mutex<Finals>>);

#[derive(Default)]
struct Finals {
    /// The newest final headers of each validator that runs.
    held: BTreeMap<PublicKey, VecDeque<(u64, Digest)>>,
    /// The lowest of their newest heights at the first launch.
    from: Option<u64>,
}

impl Finals {
    /// Keeps the newest N headers. Members can refuse an invitation that names the slot of an older one.
    fn keep(&mut self, me: &PublicKey, n: usize, height: u64, header: Digest) {
        let held = self.held.entry(me.clone()).or_default();
        held.push_back((height, header));
        held.drain(..held.len().saturating_sub(n));
    }

    /// The headers with which a signer starts. All that are under N blocks ahead start at one height, or a
    /// signer that is ahead would refuse the header of a coordinator that is behind.
    fn first(&mut self, me: &PublicKey) -> Vec<(u64, Digest)> {
        let newest = |held: &VecDeque<(u64, Digest)>| held.back().map_or(0, |header| header.0);
        let from = *self.from.get_or_insert_with(|| self.held.values().map(newest).min().unwrap_or(0));
        self.held[me].iter().filter(|header| header.0 >= from).copied().collect()
    }
}

/// A threshold signature on each final block. A height counts as served once its signature passes under a card,
/// also before the root, if there is one, has signed that card. Beside a root the signer is launched when the
/// measured span opens, so that no work of the root lies before it.
pub fn side<S: Scheme<Setup = Setup>>(
    me: PublicKey,
    party: Party<PublicKey, Chosen>,
    config: Config,
    root: Option<(MoulinRoot, Launch)>,
) -> Service<PublicKey, Digest48> {
    let start = move |Beside { mut context, channel, probe, open, .. }| -> OnFinal<Digest48> {
        let (root, launch) = root.unzip();
        let reporter = Signed(probe, context.host().fabric.clone(), root.is_some());
        let launch = launch.map(|launch| (launch.0, context.child("launch")));
        let root_key = root.as_ref().map(Root::public);
        let mut lasting = [0; 64];
        context.fill_bytes(&mut lasting);
        let (actor, mailbox) = Actor::<_, _, _, S, MoulinRoot, _>::new(
            context,
            config,
            Setup::new([1; 32], &lasting),
            &me,
            root,
            root_key,
            reporter,
            NZUsize!(256),
        );
        actor.start(channel);
        let (domain, n) = (*party.voters().domain(), party.voters().participants().len());
        let Some((finals, launch)) = launch else {
            mailbox.enter(party, 0, 0);
            return Arc::new(move |height, digest| {
                let _ = mailbox.finalized(height, digest.0, domain);
            });
        };
        finals.lock().held.insert(me.clone(), VecDeque::new());
        let (late, shared, who) = (mailbox.clone(), finals.clone(), me.clone());
        launch.spawn(move |context| async move {
            while !open.load(Relaxed) {
                context.sleep(Duration::from_millis(1)).await;
            }
            // The node enters at height 0, since a node with a part of the root that enters above the opening
            // height starts no session of the root in that window. It learns of final blocks next. A peer's
            // message that came first makes it invite for a past slot.
            let mut finals = shared.lock();
            late.enter(party, 0, 0);
            for (height, header) in finals.first(&who) {
                late.finalized(height, header, domain);
            }
        });
        Arc::new(move |height, digest| {
            let mut finals = finals.lock();
            finals.keep(&me, n, height, digest.0);
            let _ = mailbox.finalized(height, digest.0, domain);
        })
    };
    // The actor sends all pieces of a long message at once, up to 64.
    Service { most: 256 * 1024, burst: NZU32!(128), covers: true, start: Box::new(start) }
}

#[cfg(test)]
mod tests {
    use super::*;
    use commonware_cryptography::{Signer, ed25519::PrivateKey};

    #[test]
    fn signers_start_at_the_lowest_newest_height_with_n_headers_at_most() {
        let keys = [0, 1, 2].map(|seed| PrivateKey::from_seed(seed).public_key());
        let mut finals = Finals::default();
        for (key, newest) in keys.iter().zip([8, 9, 12]) {
            (1..=newest).for_each(|height| finals.keep(key, 3, height, [height as u8; 48]));
        }
        let mut first = |key| finals.first(key).iter().map(|header| header.0).collect::<Vec<_>>();
        assert_eq!([1, 0, 2].map(|i| first(&keys[i])), [vec![8, 9], vec![8], vec![10, 11, 12]]);
        finals.keep(&keys[0], 3, 9, [9; 48]);
        assert_eq!(finals.first(&keys[0]), [(8, [8; 48]), (9, [9; 48])]);
    }
}
