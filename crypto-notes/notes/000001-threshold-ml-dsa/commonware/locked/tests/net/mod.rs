//! Actors of the preparation on a simulated network with no chain.
#![allow(dead_code)]

use chain_locked::desk::{Desk, Request};
use chain_locked::locks::note;
use chain_locked::prepare::{self, Config, MAX_MESSAGE, wire::Head};
use chain_scheme::{Party, Plain, mocks::parties};
use commonware_actor::{Feedback, Unreliable};
use commonware_cryptography::ed25519::PublicKey;
use commonware_p2p::simulated::{self, Link, Network, Oracle};
use commonware_p2p::{CheckedSender, LimitedSender, Recipients, max_message_size};
use commonware_parallel::Sequential;
use commonware_runtime::deterministic::Context;
use commonware_runtime::{Clock, Handle, IoBuf, IoBufs, Quota, Storage, Supervisor};
use commonware_utils::channel::{mpsc, oneshot};
use commonware_utils::{NZU32, NZUsize, probability, test_rng};
use freshet::{Carded, Claim, PK_LEN, Rows, Setting, Shares, card::salted, table::NONE};
use std::sync::Arc;
use std::time::{Duration, SystemTime};

pub const EPOCH: u64 = 7;

/// Changes or drops a piece on its way to a member.
pub type Change = Arc<dyn Fn(usize, Head, &mut Vec<u8>) -> bool + Send + Sync>;

#[derive(Clone)]
struct Tamper<C>(C, Change, Vec<PublicKey>);

impl<C: LimitedSender<PublicKey = PublicKey>> LimitedSender for Tamper<C> {
    type PublicKey = PublicKey;
    type Checked<'a>
        = Tamper<C::Checked<'a>>
    where
        Self: 'a;

    fn check(&mut self, recipients: Recipients<PublicKey>) -> Result<Self::Checked<'_>, SystemTime> {
        Ok(Tamper(self.0.check(recipients)?, self.1.clone(), self.2.clone()))
    }
}

impl<C: CheckedSender<PublicKey = PublicKey>> CheckedSender for Tamper<C> {
    type PublicKey = PublicKey;

    fn recipients(&self) -> Vec<PublicKey> {
        self.0.recipients()
    }

    fn send(self, message: impl Into<IoBufs> + Send, priority: bool) -> Unreliable<Feedback> {
        let mut bytes = message.into().coalesce().as_ref().to_vec();
        let to = self.2.iter().position(|peer| *peer == self.0.recipients()[0]).unwrap();
        match (self.1)(to, Head::read(&bytes).unwrap().0, &mut bytes) {
            true => self.0.send(IoBuf::from(bytes), priority),
            false => Unreliable::new(Feedback::Ok),
        }
    }
}

pub struct Node {
    desk: Desk,
    requests: mpsc::UnboundedSender<Request<PublicKey, Plain>>,
    pub handle: Handle<()>,
}

pub struct Net {
    pub context: Context,
    pub oracle: Oracle<PublicKey, Context>,
    pub who: Vec<PublicKey>,
    pub parties: Vec<Party<PublicKey, Plain>>,
    pub nodes: Vec<Option<Node>>,
    /// The settings of the next node to start.
    pub config: Config<Sequential>,
    /// The senders below the actors, for messages that no actor would send.
    pub raw: Vec<Option<simulated::Sender<PublicKey, Context>>>,
    lives: u64,
}

impl Net {
    pub async fn new(context: Context, n: usize) -> Self {
        let fixture = parties::<Plain, _>(&mut test_rng(), b"chain", n as u32).0;
        let config = simulated::Config {
            max_size: max_message_size(&[MAX_MESSAGE]),
            max_peers_per_set: NZUsize!(n),
            disconnect_on_block: true,
            tracked_peer_sets: NZUsize!(1),
        };
        let who = fixture.participants;
        let (network, oracle) = Network::new_with_peers(context.child("network"), config, who.clone()).await;
        network.start();
        let (latency, jitter) = (Duration::from_millis(20), Duration::from_millis(5));
        for (a, b) in who.iter().flat_map(|a| who.iter().map(move |b| (a, b))).filter(|(a, b)| a != b) {
            let link = Link { latency, jitter, success_rate: probability!(1.0) };
            oracle.add_link(a.clone(), b.clone(), link).await.unwrap();
        }
        let config = Config {
            views: 40,
            spares: (2, 1),
            deployment: [3; 32],
            lasting: Arc::default(),
            partition: String::new(),
            patience: Duration::from_secs(10),
            wait: Duration::from_millis(300),
            rate: 5_000,
            strategy: Sequential,
        };
        let nodes = (0..n).map(|_| None).collect();
        Net { context, oracle, who, parties: fixture.schemes, nodes, config, raw: vec![None; n], lives: 0 }
    }

    pub async fn launch(&mut self, i: usize, change: Change) {
        self.lives += 1;
        let control = self.oracle.control(self.who[i].clone());
        let (sender, receiver) = control.register(0, Quota::per_second(NZU32!(2000))).await.unwrap();
        self.raw[i] = Some(sender.clone());
        let config = Config {
            lasting: Arc::new([i as u8; 32].into()),
            partition: format!("locked-{i}"),
            ..self.config.clone()
        };
        let (desk, (requests, inbox)) = (Desk::default(), mpsc::unbounded_channel());
        let context = self.context.child("prepare").with_attribute("life", self.lives);
        let channel = (Tamper(sender, change, self.who.clone()), receiver);
        let handle = prepare::start(context, config, control, channel, desk.clone(), inbox);
        let (loaded, done) = oneshot::channel();
        self.nodes[i] = Some(Node { desk, requests, handle });
        self.tell(i, Request::Load(self.who.len(), loaded));
        done.await.unwrap();
    }

    pub fn tell(&self, i: usize, request: Request<PublicKey, Plain>) {
        assert!(self.nodes[i].as_ref().unwrap().requests.send(request).is_ok());
    }

    pub fn enter(&self, i: usize) {
        self.tell(i, Request::Begin { party: self.parties[i].clone(), epoch: EPOCH });
    }

    pub fn up(&self) -> Vec<usize> {
        (0..self.who.len()).filter(|i| self.nodes[*i].is_some()).collect()
    }

    pub fn desk(&self, i: usize) -> &Desk {
        &self.nodes[i].as_ref().unwrap().desk
    }

    /// Starts the members that are not listed as off, a little apart, with the cheaters' changes.
    pub async fn begin(self, off: &[usize], cheats: &[(usize, Change)]) -> Self {
        let mut net = self;
        let n = net.who.len();
        for i in (0..n).filter(|i| !off.contains(i)) {
            let cheat = cheats.iter().find(|cheat| cheat.0 == i).map(|cheat| cheat.1.clone());
            net.launch(i, cheat.unwrap_or(Arc::new(|_, _, _| true))).await;
        }
        for i in net.up() {
            net.enter(i);
            net.context.sleep(Duration::from_millis(15)).await;
        }
        net
    }

    /// The seconds until all running members hold a card.
    pub async fn carded(&self, most: u64) -> Option<u64> {
        for tenth in 0..10 * most {
            if self.up().iter().all(|i| self.desk(*i).lock().cards.contains_key(&EPOCH)) {
                return Some(tenth / 10);
            }
            self.context.sleep(Duration::from_millis(100)).await;
        }
        None
    }

    /// Votes on each view with the kept sessions, and gives the holders and the views that were signed.
    pub fn sign(&self) -> (Vec<usize>, usize) {
        let setting = Setting::new(self.who.len()).unwrap();
        let card = self.desk(self.up()[0]).lock().cards[&EPOCH].clone();
        let carded = Carded::read(&setting, &card).unwrap().0;
        assert_eq!(carded.terms.note, note(self.parties[0].voters().domain(), EPOCH));
        let kept = |i: usize| {
            let desk = self.desk(i).lock();
            let (table, bytes) = desk.kept.get(&EPOCH)?.iter().find(|kept| kept.0.tab == carded.tab)?.clone();
            Some((i, freshet::stored::load(&table, i + 1, &bytes).unwrap(), table))
        };
        let mut held: Vec<_> = self.up().into_iter().filter_map(kept).collect();
        let (table, order) = (held[0].2.clone(), (1..=setting.n).rev().collect::<Vec<_>>());
        let mut signed = 0;
        for place in (0..self.config.views).filter(|place| table.nonce(*place) != NONE) {
            let m = [&(place as u64 + 1).to_be_bytes()[..], &[56], &carded.terms.note, b"block"].concat();
            let mut rows = Rows::new(&setting, &table.tab, &m);
            let mut shares = Shares::new(&setting, &table.tab, &m);
            for (i, holding, _) in &mut held {
                rows.add(&setting, *i + 1, &holding.notarize(&table, &m).unwrap()).unwrap();
            }
            let opened = Claim::read(&setting, &m, &rows.open(&setting, &order).unwrap().0).unwrap().accept();
            for (i, holding, _) in &mut held {
                shares.add(&setting, *i + 1, &holding.finalize(&table, &m, &opened).unwrap()).unwrap();
            }
            let (made, _) = shares.assemble(&table, &opened, &[1; 32], &order).unwrap();
            let key = &carded.terms.keys[PK_LEN * (place / carded.terms.span)..][..PK_LEN];
            harness::stock::assert_verifies(key, b"", &salted(&made[..48], &m), &made[48..]);
            signed += 1;
        }
        (held.iter().map(|h| h.0).collect(), signed)
    }

    pub async fn files(&self, i: usize) -> usize {
        self.context.scan(&format!("locked-{i}")).await.map_or(0, |files| files.len())
    }
}
