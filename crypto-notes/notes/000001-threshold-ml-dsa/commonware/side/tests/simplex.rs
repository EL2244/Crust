//! The actor beside unpatched Simplex, on chains with turns.

#[path = "../../epochs/tests/testnet/mod.rs"]
mod testnet;

use chain_core::Digest;
use chain_epochs::Lists;
use chain_scheme::RustCrypto;
use chain_side::actor::{Actor, Mailbox};
use chain_side::mocks::IdealRoot;
use chain_side::nilas::{Nilas, Setup};
use chain_side::signer::Root;
use chain_side::wire::Form;
use chain_side::{Config, Out, Ranges, Scheme, card, range::Range};
use commonware_actor::Feedback;
use commonware_consensus::Reporter;
use commonware_macros::select;
use commonware_p2p::Receiver as _;
use commonware_runtime::{Handle, Runner as _, Supervisor as _, deterministic::Runner};
use commonware_utils::NZUsize;
use harness::stock::assert_verifies;
use std::collections::BTreeMap;
use std::sync::{Arc, Mutex};
use testnet::{Id, Options, Testnet, params};

/// All that the actors have reported.
#[derive(Default)]
struct Seen {
    signed: BTreeMap<u64, (Digest, Digest, Vec<u8>)>,
    cards: BTreeMap<(Digest, Form), (Vec<u8>, Vec<u8>)>,
    released: Vec<usize>,
}

#[derive(Clone)]
struct Log(usize, Arc<Mutex<Seen>>);

impl Reporter for Log {
    type Activity = Out;

    fn report(&mut self, out: Out) -> Feedback {
        let mut seen = self.1.lock().unwrap();
        match out {
            Out::Signed { height, header, card, signature } => {
                let first = seen.signed.entry(height).or_insert((header, card, signature));
                assert_eq!(first.0, header);
            }
            Out::Card { form, digest, card, certificate } => {
                seen.cards.insert((digest, form), (card, certificate));
            }
            Out::Released => seen.released.push(self.0),
            _ => {}
        }
        Feedback::Ok
    }
}

/// The mailboxes of the actors that run.
type Boxes = Arc<Mutex<BTreeMap<usize, Mailbox<Id, RustCrypto>>>>;

struct Chain<F = Lists> {
    net: Testnet<F>,
    boxes: Boxes,
    seen: Arc<Mutex<Seen>>,
    config: Config,
    root: Vec<u8>,
    lives: u64,
}

impl<F: chain_epochs::Form<Id, RustCrypto>> Chain<F> {
    async fn start<R: Root>(&mut self, i: usize, part: Option<R>) -> Handle<()> {
        self.start_with::<Nilas, R>(i, part).await
    }

    async fn start_with<S: Scheme<Setup = Setup>, R: Root>(
        &mut self,
        i: usize,
        part: Option<R>,
    ) -> Handle<()> {
        self.lives += 1;
        let (actor, mailbox) = Actor::<_, _, _, S, R, _>::new(
            self.net.context.child("side").with_attribute("life", self.lives),
            self.config.clone(),
            Setup::new([1; 32], &[i as u8; 64]),
            &self.net.ids[i],
            part,
            Some(self.root.clone()),
            Log(i, self.seen.clone()),
            NZUsize!(64),
        );
        self.boxes.lock().unwrap().insert(i, mailbox.clone());
        let handle = actor.start(self.net.channel(i, 6).await);
        self.net.start_observed(i, self.net.options, Box::new(mailbox)).await;
        handle
    }

    /// Each signature is on the block that node `i` holds. A client with the root key alone takes a
    /// header at `height` or above.
    async fn check(&self, i: usize, height: u64) {
        let signed = self.seen.lock().unwrap().signed.clone();
        let mut taken = 0;
        for (at, (digest, card, signature)) in &signed {
            let Some(block) = self.net.node(i).block(*at).await else { continue };
            let header = block.inner().header();
            assert_eq!(header.digest(), *digest);
            let rooted = self.seen.lock().unwrap().cards.get(&(*card, Form::Rooted)).cloned();
            if let Some((card, certificate)) = rooted.filter(|_| *at >= height) {
                assert!(card::rooted(&self.root, &card, &certificate));
                assert!(card::signed(self.config.slots, &card, header, signature));
                let key = card::Card::decode(&card).unwrap().key;
                assert_verifies(&key, b"", &card::on_header(digest), signature);
                taken += 1;
            }
        }
        assert!(taken > 0, "no header from {height} on has a rooted signature");
    }
}

#[test]
fn headers_are_signed_across_turns_restarts_and_a_stopped_validator() {
    Runner::seeded(1).start(|context| async move {
        let net = Testnet::new(context, params(20, 2), 4, 4, Options::default()).await;
        let parts = IdealRoot::deal(&[1; 32], 4, 3, 5, 1000);
        let config = Config { slots: 4, window: 8, root_wait: 200, wait: 200, ..Config::default() };
        let mut chain = Chain {
            net,
            boxes: Boxes::default(),
            seen: Arc::default(),
            config,
            root: parts[0].public(),
            lives: 0,
        };
        let mut actors = Vec::new();
        for (i, part) in parts.into_iter().enumerate() {
            actors.push(chain.start(i, Some(part)).await);
        }
        chain.net.reach(&[0, 1, 2, 3], 70).await;
        let signed = chain.seen.lock().unwrap().signed.len();
        assert!(signed >= 60, "{signed} of 70 headers");
        chain.check(0, 60).await;

        // Validator 3 stops, and comes back with no part of the root.
        chain.net.stop(3).await;
        actors[3].abort();
        chain.net.reach(&[0, 1, 2], 100).await;
        chain.check(0, 90).await;
        chain.start(3, None::<IdealRoot>).await;
        chain.net.reach(&[0, 1, 2, 3], 150).await;
        chain.check(3, 140).await;
        assert!(chain.seen.lock().unwrap().signed.keys().any(|h| *h > 120 && h % 4 == 3));
        assert_eq!(chain.net.blocked().await, []);
    });
}

#[test]
fn range_keys_sign_across_a_turn_and_beside_a_stopped_validator() {
    Runner::seeded(3).start(|context| async move {
        let net = Testnet::new(context, params(100, 2), 4, 4, Options::default()).await;
        let mut parts = IdealRoot::deal(&[1; 32], 4, 3, 5, 1000);
        parts.iter_mut().for_each(|part| part.replays = true);
        let ranges = Ranges { shift: 16, keys: 3, spares: (6, 3), pace: 100_000 };
        let config = Config { slots: 32, window: 8, root_wait: 200, wait: 200, ranges, ..Config::default() };
        let mut chain = Chain {
            net,
            boxes: Boxes::default(),
            seen: Arc::default(),
            config,
            root: parts[0].public(),
            lives: 0,
        };
        let mut actors = Vec::new();
        for (i, part) in parts.into_iter().enumerate() {
            actors.push(chain.start_with::<Range, _>(i, Some(part)).await);
        }
        chain.net.reach(&[0, 1, 2, 3], 120).await;
        chain.net.stop(3).await;
        actors[3].abort();
        chain.net.reach(&[0, 1, 2], 190).await;
        let signed =
            |from, to| chain.seen.lock().unwrap().signed.range(from..to).map(|(h, _)| *h).collect::<Vec<_>>();
        assert_eq!(signed(90, 115), (90..115).collect::<Vec<_>>());
        assert_eq!(signed(130, 180), (130..180).filter(|h| h % 4 != 3).collect::<Vec<_>>());
        chain.net.reach(&[0, 1, 2], 320).await;
        chain.check(0, 300).await;
    });
}

#[test]
fn the_root_key_moves_to_a_new_committee() {
    Runner::seeded(2).start(|context| async move {
        let net = Testnet::new(context, params(30, 0), 6, 4, Options::default()).await;
        let ids: Vec<_> = net.ids.iter().map(|id| chain_core::hash::identity(id.as_ref())).collect();
        let parts = chain_side::mocks::launch(&ids, 4, false);
        let config = Config { window: 80, slots: 32, ahead: 16, ..Config::default() };
        let mut chain = Chain {
            net,
            boxes: Boxes::default(),
            seen: Arc::default(),
            config,
            root: parts[0].public(),
            lives: 0,
        };
        for (i, part) in parts.into_iter().enumerate() {
            chain.start(i, Some(part)).await;
        }
        chain.net.reach(&[0], 100).await;
        chain.check(0, 90).await;
        let change = chain.net.change(1, &[2, 3, 4, 5], &[4, 5]).await;
        assert!(chain.net.submit(&change, &[0, 1, 2]).await);
        chain.net.pass_turn(&[0, 1, 2, 3, 4, 5], 0).await;
        let turn = chain.net.status(4).await.origin.height;
        chain.net.reach(&[4], turn + 200).await;
        assert!([0, 1].iter().all(|i| chain.seen.lock().unwrap().released.contains(i)));
        chain.net.stop(0).await;
        chain.net.stop(1).await;
        // The new holders alone certify the keys of later generations.
        chain.net.reach(&[4], turn + 400).await;
        chain.check(4, turn + 390).await;
    });
}

/// A holder starts its actor after the turn at which two other holders left.
#[test]
fn a_restarted_actor_reaches_the_leavers_that_it_is_told_of() {
    for told in [false, true] {
        Runner::seeded(4).start(|context| async move {
            let net = Testnet::new(context, params(30, 0), 6, 4, Options::default()).await;
            let ids: Vec<_> = net.ids.iter().map(|id| chain_core::hash::identity(id.as_ref())).collect();
            let part = chain_side::mocks::launch(&ids, 4, false).remove(2);
            let config = Config { window: 20, ..Config::default() };
            let (boxes, seen, root) = (Boxes::default(), Arc::default(), part.public());
            let mut chain = Chain { net, boxes, seen, config, root, lives: 0 };
            chain.net.start_all(0..6).await;
            let change = chain.net.change(1, &[2, 3, 4, 5], &[4, 5]).await;
            assert!(chain.net.submit(&change, &[0, 1, 2]).await);
            chain.net.pass_turn(&[0, 1, 2, 3, 4, 5], 0).await;
            let (_, mut leaver) = chain.net.channel(0, 6).await;
            chain.net.stop(2).await;
            chain.start(2, Some(part)).await;
            if told {
                chain.boxes.lock().unwrap()[&2].linked(chain.net.ids[..2].to_vec());
            }
            let height = chain.net.status(2).await.origin.height + 100;
            let reached = select! {
                _ = leaver.recv() => true,
                _ = chain.net.reach(&[2], height) => false,
            };
            assert_eq!(reached, told);
        });
    }
}
