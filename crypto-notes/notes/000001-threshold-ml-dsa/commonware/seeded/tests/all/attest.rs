//! The aggregation engine on attestations of headers, for one term of a chain.

use crate::common::{Id, Keys, LIMIT, channel, network};
use chain_core::{
    NONE,
    client::Client,
    header::{Header, domain_after, follows},
};
use chain_scheme::{
    Digest48, List, Party, Voters,
    aggregation::{Purpose, Scheme},
};
use commonware_actor::Feedback;
use commonware_consensus::{
    Automaton, IndexSubscription, Monitor, Reporter,
    aggregation::{self, Engine, max_payload_size, types::Activity},
    types::{Epoch, EpochDelta, Height, HeightDelta},
};
use commonware_cryptography::certificate::{ConstantProvider, Verifier};
use commonware_parallel::Sequential;
use commonware_runtime::{Clock, Runner, Supervisor as _, buffer::paged::CacheRef, deterministic};
use commonware_storage::journal::segmented::variable::{Config, Journal};
use commonware_utils::{
    NZDuration, NZU16, NZU64, NZUsize,
    channel::{fallible::OneshotExt, oneshot, ring},
    ordered::Map,
    sync::Mutex,
};
use std::{
    collections::BTreeMap,
    sync::Arc,
    time::{Duration, SystemTime},
};

const LENGTH: u64 = 8;
/// The turn that starts the term, and the one that ends it.
const OPENS: u64 = 7;
const ENDS: u64 = 31;
const SECTION: u64 = 4;

/// Headers from genesis to the first one above the term. Genesis and both turns name `next`.
fn chain(next: [u8; 48]) -> Vec<Header> {
    let mut headers = vec![Header { height: 0, parent: NONE, domain: NONE, next, body: [1; 48] }];
    for height in 1..=ENDS + 1 {
        let parent = &headers[height as usize - 1];
        let next = if height == OPENS || height == ENDS { next } else { NONE };
        let header =
            Header { height, parent: parent.digest(), domain: domain_after(parent), next, body: [1; 48] };
        assert!(follows(LENGTH, parent, &header));
        headers.push(header);
    }
    headers
}

/// When headers become final, and what the application does with a request that comes earlier.
#[derive(Clone, Copy, PartialEq)]
enum Finality {
    /// All headers are final at the start.
    AtOnce,
    /// Two headers of the term are final at the start, one more follows each second, and requests wait.
    Held,
    /// The same, and early requests are dropped.
    Dropped,
}

/// Gives the digests of the final headers that name the domain of the term, and drops requests for other terms.
#[derive(Clone)]
struct InTerm {
    headers: Arc<Vec<Header>>,
    finality: Finality,
    clock: Arc<deterministic::Context>,
    start: SystemTime,
}

impl Automaton for InTerm {
    type Context = Height;
    type Digest = Digest48;

    async fn propose(&mut self, height: Height) -> oneshot::Receiver<Digest48> {
        let (sender, receiver) = oneshot::channel();
        let domain = self.headers[OPENS as usize].digest();
        let due = self.start + Duration::from_secs(height.get().saturating_sub(OPENS + 2));
        if self.finality == Finality::Held {
            self.clock.sleep_until(due).await;
        }
        let ready = self.finality == Finality::AtOnce || self.clock.current() >= due;
        if let Some(header) = self.headers.get(height.get() as usize)
            && ready
            && header.domain == domain
        {
            sender.send_lossy(Digest48(header.digest()));
        }
        receiver
    }

    async fn verify(&mut self, _: Height, _: Digest48) -> oneshot::Receiver<bool> {
        unreachable!("the engine asks for digests alone")
    }
}

/// An epoch that never ends.
#[derive(Clone, Default)]
struct OneEpoch(Arc<Mutex<Vec<ring::Sender<Epoch>>>>);

impl Monitor for OneEpoch {
    type Index = Epoch;

    async fn subscribe(&mut self) -> (Epoch, IndexSubscription<Epoch>) {
        let (sender, receiver) = ring::channel(NZUsize!(1));
        self.0.lock().push(sender);
        (Epoch::new(1), receiver)
    }
}

/// What an engine has reported.
#[derive(Default)]
struct Seen {
    lists: BTreeMap<u64, List>,
    tip: u64,
}

#[derive(Clone, Default)]
struct Formed(Arc<Mutex<Seen>>);

impl Reporter for Formed {
    type Activity = Activity<Scheme<Id>, Digest48>;

    fn report(&mut self, activity: Self::Activity) -> Feedback {
        let mut seen = self.0.lock();
        match activity {
            Activity::Certified(held) => {
                seen.lists.insert(held.item.height.get(), held.certificate);
            }
            Activity::Tip(tip) => seen.tip = tip.get(),
            Activity::Ack(_) => {}
        }
        Feedback::Ok
    }
}

/// The heights with a list and the tip of each running node after a minute. Each node starts on a journal with the
/// given tip, where 0 stands for an empty journal, or does not start. A client takes each list.
fn play(tips: [Option<u64>; 4], window: u64, finality: Finality) -> Vec<(Vec<u64>, u64)> {
    deterministic::Runner::timed(LIMIT).start(|mut context| async move {
        let keys = Keys::new(&mut context, 4);
        let listed = keys.ids.iter().cloned().zip(keys.secrets.iter().map(|secret| secret.public().clone()));
        let headers = Arc::new(chain(keys.voters.committee().digest()));
        let voters = Voters::named_by(&headers[OPENS as usize], &Map::from_iter_dedup(listed)).unwrap();
        let size = commonware_p2p::max_message_size(&[max_payload_size::<Scheme<Id>, Digest48>()]);
        let oracle = network(&context, &keys.ids, size).await;
        let (clock, start) = (Arc::new(context.child("clock")), context.current());
        let mut nodes = Vec::new();
        for (i, tip) in tips.into_iter().enumerate() {
            let Some(tip) = tip else { continue };
            let context = context.child("node").with_attribute("index", i);
            let (partition, cache) = (format!("attest-{i}"), CacheRef::new(NZU16!(1024), NZUsize!(16)));
            if tip > 0 {
                let config = Config {
                    partition: partition.clone(),
                    compression: None,
                    codec_config: Scheme::<Id>::certificate_codec_config_unbounded(),
                    page_cache: cache.clone(),
                    write_buffer: NZUsize!(4096),
                };
                let journal = Journal::init(context.child("tip"), config).await.unwrap();
                let entry = Activity::<Scheme<Id>, Digest48>::Tip(Height::new(tip));
                journal.append(tip / SECTION, &entry).await.unwrap().0.sync_all().await.unwrap();
            }
            let party = Party::signer(voters.clone(), &keys.ids[i], keys.secrets[i].clone()).unwrap();
            let formed = Formed::default();
            let config = aggregation::Config {
                monitor: OneEpoch::default(),
                provider: ConstantProvider::new(Scheme::new(party, Purpose::Attest)),
                automaton: InTerm { headers: headers.clone(), finality, clock: clock.clone(), start },
                reporter: formed.clone(),
                blocker: oracle.control(keys.ids[i].clone()),
                priority_acks: false,
                rebroadcast_timeout: NZDuration!(Duration::from_millis(500)),
                epoch_bounds: (EpochDelta::new(1), EpochDelta::new(1)),
                window: window.try_into().unwrap(),
                activity_timeout: HeightDelta::new(64),
                journal_partition: partition,
                journal_write_buffer: NZUsize!(4096),
                journal_replay_buffer: NZUsize!(4096),
                journal_heights_per_section: NZU64!(SECTION),
                journal_compression: None,
                journal_page_cache: cache,
                strategy: Sequential,
            };
            let engine = Engine::new(context.child("engine"), config);
            engine.start(channel(&oracle, &keys.ids[i], 0).await);
            nodes.push(formed);
        }
        context.sleep(Duration::from_secs(60)).await;
        assert!(oracle.blocked().await.unwrap().is_empty());

        let committee = voters.committee().encode();
        for node in &nodes {
            let mut client = Client::start(LENGTH, &headers[OPENS as usize], &committee).unwrap();
            for (height, list) in &node.0.lock().lists {
                let header = &headers[*height as usize];
                assert!(match *height {
                    ENDS => client.turn(header, list.bytes(), &committee),
                    _ => client.step_attested(header, 3, list.bytes()),
                });
            }
        }
        nodes
            .iter()
            .map(|node| node.0.lock())
            .map(|seen| (seen.lists.keys().copied().collect(), seen.tip))
            .collect()
    })
}

/// The heights with a list at all running nodes, if they start together on final headers.
fn attested(tips: [Option<u64>; 4], window: u64) -> Vec<u64> {
    let nodes = play(tips, window, Finality::AtOnce);
    (0..=ENDS + 1).filter(|height| nodes.iter().all(|node| node.0.contains(height))).collect()
}

fn heights(low: u64, high: u64) -> Vec<u64> {
    (low..=high).collect()
}

#[test]
fn engines_on_empty_journals_stop_after_their_first_window() {
    assert!(attested([Some(0); 4], 4).is_empty());
    assert_eq!(attested([Some(0); 4], 12), heights(OPENS + 1, 11));
}

#[test]
fn engines_from_one_above_the_turn_attest_the_whole_term() {
    assert_eq!(attested([Some(OPENS + 1); 4], 4), heights(OPENS + 1, ENDS));
    assert_eq!(
        attested([Some(OPENS + 1), Some(OPENS + 1), Some(OPENS + 1), None], 4),
        heights(OPENS + 1, ENDS)
    );
    assert_eq!(attested([Some(OPENS); 4], 4), heights(OPENS + 1, OPENS + 3));
    assert_eq!(attested([Some(OPENS + 3); 4], 4), heights(OPENS + 3, ENDS));
}

#[test]
fn requests_must_wait_until_the_header_is_final() {
    let tips = [Some(OPENS + 1); 4];
    assert_eq!(play(tips, 4, Finality::Held), vec![(heights(OPENS + 1, ENDS), ENDS + 1); 4]);
    assert_eq!(play(tips, 4, Finality::Dropped), vec![(heights(OPENS + 1, OPENS + 2), OPENS + 3); 4]);
}
