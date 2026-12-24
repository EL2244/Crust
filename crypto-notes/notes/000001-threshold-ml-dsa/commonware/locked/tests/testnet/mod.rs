//! A chain of nodes on Freshet, on the deterministic runtime and the simulated network.

#![allow(dead_code)]

use bytes::Bytes;
use chain_core::{
    committee::{faults, quorum},
    list,
    vote::Proposal,
};
use chain_epochs::{
    Block, Change, Channels, Mailbox, Params, mailbox::Status, max_payload_size, observer::Rota,
    rules::committee,
};
use chain_locked::{
    Cut, Deliver, Service, Trim,
    client::Keys,
    desk::{Desk, Request},
    locks::{members, message},
    mocks::Dealt,
    prepare,
    service::{self, max_record},
};
use chain_relay::{Place, Settings};
use chain_scheme::{Backend, Digest48, Party, Plain, Signature, VoteKey};
use commonware_cryptography::{
    Sha256, Signer as _,
    ed25519::{PrivateKey, PublicKey},
};
use commonware_p2p::simulated::{self, Link, Network, Oracle};
use commonware_parallel::Sequential;
use commonware_runtime::{Clock, Handle, Quota, Spawner as _, Supervisor as _, deterministic::Context};
use commonware_utils::{
    NZU32, NZUsize, Participant,
    channel::{mpsc, oneshot},
    ordered::Map,
    probability,
    sync::Mutex,
};
use freshet::{FINAL_LEN, PK_LEN, card, members::retirement};
use harness::{seed::fixed, stock::assert_verifies};
use std::{
    collections::{BTreeMap, btree_map::Entry},
    num::NonZeroUsize,
    sync::Arc,
    time::Duration,
};

pub type Id = PublicKey;
pub type Form = Service<Id, Plain>;

/// The heights of an epoch.
pub const L: u64 = 30;
/// The views of a session.
pub const VIEWS: usize = 40;

/// A session of the ideal dealer, with the signatures that nodes have given on it.
struct Offer {
    dealt: Dealt,
    vouches: BTreeMap<Participant, Signature>,
    calls: BTreeMap<Participant, Signature>,
}

/// The stand-in for the actors that prepare sessions. All nodes share it, as they share a network.
#[derive(Clone, Default)]
pub struct Bank(Arc<Mutex<Vault>>);

#[derive(Default)]
struct Vault {
    offers: BTreeMap<u64, Offer>,
    desks: BTreeMap<usize, Desk>,
    /// What each node has on disk: the epochs that it holds, with its place.
    disks: BTreeMap<usize, BTreeMap<u64, usize>>,
}

impl Vault {
    fn load(&self, node: usize) {
        for (epoch, index) in self.disks.get(&node).into_iter().flatten() {
            let dealt = &self.offers[epoch].dealt;
            let kept = (dealt.table.clone(), dealt.holdings[*index].clone().into());
            self.desks[&node].lock().kept.insert(*epoch, vec![kept]);
        }
    }
}

impl Bank {
    /// `holds` tells whether the node keeps what it vouches for.
    async fn serve(
        self,
        node: usize,
        holds: bool,
        desk: Desk,
        mut requests: mpsc::UnboundedReceiver<Request<Id, Plain>>,
    ) {
        self.0.lock().desks.insert(node, desk.clone());
        let mut running: Option<Party<Id, Plain>> = None;
        while let Some(request) = requests.recv().await {
            let mut vault = self.0.lock();
            match request {
                Request::Load(_, reply) => {
                    vault.load(node);
                    let _ = reply.send(());
                }
                Request::Begin { party, epoch } => {
                    let (voters, n) = (party.voters(), party.voters().committee().size());
                    let offer = vault.offers.entry(epoch).or_insert_with(|| Offer {
                        dealt: Dealt::new(n, voters.domain(), epoch, VIEWS, &[epoch as u8; 32], |_, _| ()),
                        vouches: BTreeMap::new(),
                        calls: BTreeMap::new(),
                    });
                    let members = members(&offer.dealt.setting, voters.committee(), voters.domain()).unwrap();
                    let table = &offer.dealt.table;
                    let body = card::statement(&members, &table.tab, &table.terms);
                    let (index, vouch) = party.sign(&body).unwrap();
                    offer.vouches.insert(index, vouch);
                    let list = voters.assemble(quorum(n), offer.vouches.clone().into_iter());
                    let card =
                        list.ok().map(|list| Bytes::from([offer.dealt.card(), list.to_vec()].concat()));
                    if holds {
                        vault.disks.entry(node).or_default().insert(epoch, index.into());
                        vault.load(node);
                    }
                    for desk in vault.desks.values() {
                        desk.lock().cards.extend(card.clone().map(|card| (epoch, card)));
                    }
                }
                Request::Running { party, .. } => running = Some(party),
                Request::Retire { epoch } => {
                    let (party, offer) = (running.as_ref().unwrap(), vault.offers.get_mut(&epoch).unwrap());
                    offer.calls.extend(party.sign(&retirement(&offer.dealt.table.tab)));
                    let count = faults(offer.dealt.setting.n) + 1;
                    let calls = party.voters().assemble(count, offer.calls.clone().into_iter()).ok();
                    for desk in vault.desks.values() {
                        desk.lock().retirements.extend(calls.clone().map(|calls| (epoch, calls)));
                    }
                }
                Request::Erase { below, above } => {
                    vault.disks.entry(node).or_default().retain(|epoch, _| (below..=above).contains(epoch));
                    desk.lock().kept.retain(|epoch, _| (below..=above).contains(epoch));
                }
                Request::Halt(reply) => {
                    vault.disks.remove(&node);
                    desk.lock().kept.clear();
                    let _ = reply.send(());
                }
                Request::Recorded { .. } | Request::Retired { .. } => {}
            }
        }
    }

    /// The node loses its sessions while it is down.
    pub fn wipe(&self, node: usize) {
        self.0.lock().disks.remove(&node);
    }
}

pub struct Testnet {
    pub context: Context,
    pub oracle: Oracle<Id, Context>,
    pub params: Params,
    pub ids: Vec<Id>,
    pub genesis: Block<Id>,
    pub bank: Bank,
    /// Sessions are prepared by the members, and not by the stand-in.
    pub real: bool,
    /// The time that the stand-in needs to read its disk.
    pub load: Duration,
    first: usize,
    nodes: BTreeMap<usize, (Mailbox<Id>, Form, Handle<()>)>,
    lives: u64,
}

pub fn genesis_seed(i: usize) -> [u8; 32] {
    fixed("chain-locked/genesis-key", i as u64)
}

impl Testnet {
    /// A network of `all` nodes, of which the first `first` are the committee of genesis.
    pub async fn new(context: Context, refresh: u64, all: usize, first: usize) -> Self {
        let params = Params {
            length: L,
            refresh,
            quiet: 1,
            extra: 0,
            distinct: false,
            labelled: false,
            addressed: true,
            form: 2,
            max_members: 10,
            max_items: 8,
            max_payload: max_record(10) + 64,
        };
        let mut ids: Vec<Id> = (0..all as u64).map(|i| PrivateKey::from_seed(i).public_key()).collect();
        ids.sort();
        let key = |i| VoteKey::new(Plain::generate(&genesis_seed(i)).1);
        let members = Map::from_iter_dedup((0..first).map(|i| (ids[i].clone(), key(i))));
        let genesis =
            Block::genesis_with(&params, members, Vec::new(), &fixed("launch", 0)).expect("genesis");
        let config = simulated::Config {
            max_size: max_payload_size::<Id, Plain, Form>(&params).max(prepare::MAX_MESSAGE) as u32,
            max_peers_per_set: NonZeroUsize::new(all).expect("some nodes"),
            disconnect_on_block: true,
            tracked_peer_sets: NZUsize!(2),
        };
        let (network, oracle) = Network::new_with_peers(context.child("network"), config, ids.clone()).await;
        network.start();
        let link = Link {
            latency: Duration::from_millis(20),
            jitter: Duration::from_millis(2),
            success_rate: probability!(1.0),
        };
        for (a, b) in ids.iter().flat_map(|a| ids.iter().map(move |b| (a, b))).filter(|(a, b)| a != b) {
            oracle.add_link(a.clone(), b.clone(), link.clone()).await.expect("linked");
        }
        let (bank, nodes) = (Bank::default(), BTreeMap::new());
        Testnet {
            context,
            oracle,
            params,
            ids,
            genesis,
            bank,
            real: false,
            load: Duration::ZERO,
            first,
            nodes,
            lives: 0,
        }
    }

    /// Starts node `i`, or starts it again on its stores. A newcomer may walk to the newest turn.
    pub async fn start_with(&mut self, i: usize, walk: bool, holds: bool) {
        self.lives += 1;
        let context =
            self.context.child("node").with_attribute("index", i).with_attribute("life", self.lives);
        let (me, control) = (self.ids[i].clone(), self.oracle.control(self.ids[i].clone()));
        let mut channels = Vec::new();
        for channel in 0..7 {
            let quota = Quota::per_second(NZU32!(4096));
            channels.push(control.register(channel, quota).await.expect("registered"));
        }
        let (params, genesis, peers) = (self.params, self.genesis.clone(), self.oracle.manager());
        if i < self.first {
            let install = chain_epochs::store::install;
            install(context.child("install"), format!("keys-{i}"), &genesis_seed(i), &[0; 32]).await;
        }
        let bootstrap = self.nodes.keys().map(|other| self.ids[*other].clone()).collect();
        let (bank, real, (sender, receiver)) = (self.bank.clone(), self.real, oneshot::channel());
        let load = self.load;
        // One task holds the node and its services, so that all stop at once.
        let handle = context.spawn(move |context| async move {
            let mut next = || channels.pop().expect("seven channels");
            let (partition, patience) = (format!("board-{i}"), Duration::from_millis(800));
            let config = service::Config { params, filler: 64, partition, patience };
            let started = service::start(context.child("board"), config).await;
            let (form, rota) = (started.form, Rota::default());
            let (channel, desk, requests) = (next(), started.desk, started.requests);
            if real {
                let config = prepare::Config {
                    views: VIEWS,
                    spares: (4, 2),
                    deployment: [3; 32],
                    lasting: Arc::new(fixed("chain-locked/lasting", i as u64).into()),
                    partition: format!("sessions-{i}"),
                    patience: Duration::from_millis(700),
                    wait: Duration::from_millis(60),
                    rate: 100_000,
                    strategy: Sequential,
                };
                prepare::start(context.child("prepare"), config, control.clone(), channel, desk, requests);
            } else {
                context.child("bank").spawn(move |context| async move {
                    context.sleep(load).await;
                    bank.serve(i, holds, desk, requests).await
                });
            }
            let config = chain_epochs::Config::<_, Plain, _, _, _, _> {
                me: me.clone(),
                params,
                genesis,
                form: form.clone(),
                blocker: control.clone(),
                peers,
                directory: Box::new(()),
                observer: Box::new(rota.clone()),
                strategy: Sequential,
                partition: format!("node-{i}"),
                key_partition: format!("keys-{i}"),
                bootstrap,
                walk,
                trusted: None,
                attest_every: 0,
                payload: 64,
                timeout: Duration::from_millis(400),
                tick: Duration::from_millis(500),
            };
            let (gossip, broadcast, backfill, resolver) = (next(), next(), next(), next());
            let relay = chain_relay::Config {
                me: me.clone(),
                place: Place::Multiplexer,
                committees: move |epoch| rota.voters(epoch),
                layout: Cut,
                blocker: control,
                settings: Settings::default(),
            };
            let start = chain_relay::start::<Digest48, Sha256, _, _, _, _, _, _, _, _>;
            let relay = start(context.child("relay"), relay, next(), next());
            let votes = (Trim(relay.votes.0), Trim(relay.votes.1));
            let certificates = (relay.certificates.0, Deliver::new(relay.certificates.1, me, started.inbox));
            let channels = Channels { votes, certificates, resolver, backfill, broadcast, gossip };
            let (mailbox, handle) = chain_epochs::start(context.child("node"), config, channels);
            let _ = sender.send((mailbox, form));
            let _ = handle.await;
        });
        let (mailbox, form) = receiver.await.expect("the node starts");
        assert!(self.nodes.insert(i, (mailbox, form, handle)).is_none(), "node {i} runs already");
    }

    pub async fn start(&mut self, nodes: impl IntoIterator<Item = usize>) {
        for i in nodes {
            self.start_with(i, false, true).await;
        }
    }

    pub async fn stop(&mut self, i: usize) {
        let (_, _, handle) = self.nodes.remove(&i).expect("the node runs");
        handle.abort();
        let _ = handle.await;
        self.context.sleep(Duration::from_millis(1)).await;
    }

    pub fn node(&self, i: usize) -> &Mailbox<Id> {
        &self.nodes[&i].0
    }

    pub fn form(&self, i: usize) -> &Form {
        &self.nodes[&i].1
    }

    pub async fn status(&self, i: usize) -> Status<Id> {
        self.node(i).status().await.expect("the node runs")
    }

    pub async fn reach(&self, nodes: &[usize], height: u64) {
        let deadline = self.context.current() + Duration::from_secs(300);
        for i in nodes {
            while self.status(*i).await.tip.height < height {
                assert!(self.context.current() < deadline, "height {height} was not reached");
                self.context.sleep(Duration::from_millis(10)).await;
            }
        }
    }

    /// The heights below `height` that node `i` shows as final on one signature, and on a list. A client checks each
    /// signature on the card that the chain recorded, cut to f + 1 vouches.
    pub async fn watch(&self, i: usize, height: u64) -> (Vec<u64>, Vec<u64>) {
        let deadline = self.context.current() + Duration::from_secs(300);
        let (mut seen, mut terms) = (BTreeMap::new(), BTreeMap::new());
        loop {
            let status = self.status(i).await;
            if status.tip.height >= height {
                break;
            }
            assert!(self.context.current() < deadline, "height {height} was not reached");
            let at = (status.tip.height + 1) / L;
            terms.insert(at, (committee(&self.params, &status.members).unwrap(), self.form(i).card(at)));
            seen.extend(self.node(i).finalized().await.map(|held| (held.header.height, held)));
            self.context.sleep(Duration::from_millis(5)).await;
        }
        let (mut signed, mut listed, mut known) = (Vec::new(), Vec::new(), BTreeMap::new());
        for (at, held) in seen.range(..height) {
            if held.list.len() != FINAL_LEN {
                listed.push(*at);
                continue;
            }
            signed.push(*at);
            if let Entry::Vacant(place) = known.entry(at / L) {
                let (committee, front) = &terms[&(at / L)];
                let card = self.card(i, at / L, front.as_ref().unwrap(), committee.size()).await;
                place.insert(Keys::new(committee, &held.header.domain, at / L, &card).unwrap());
            }
            let passes =
                |length, view| known[&(at / L)].is_final(length, &held.header, view, held.parent, &held.list);
            assert!(passes(L, held.view) && !passes(L, held.view + 1) && !passes(10 * L, held.view));
            assert!(!passes(0, held.view));
            let (payload, front) = (held.header.digest().to_vec(), terms[&(at / L)].1.as_ref().unwrap());
            let proposal = Proposal { epoch: at / L, view: held.view, parent: held.parent, payload };
            let signed = card::salted(&held.list[..48], &message(&held.header.domain, &proposal));
            assert_verifies(&front[front.len() - PK_LEN..], b"", &signed, &held.list[48..]);
        }
        (signed, listed)
    }

    /// The kinds of the records in the blocks of an epoch, by height.
    pub async fn records(&self, i: usize, epoch: u64) -> BTreeMap<u64, Bytes> {
        let mut found = BTreeMap::new();
        for height in (epoch * L).max(1)..(epoch + 1) * L {
            let block = self.node(i).block(height).await;
            found.extend(block.map(|b| (height, b.inner().payload().clone())).filter(|(_, p)| p[0] != 0));
        }
        found
    }

    /// The card for an epoch, from the block that records it.
    pub async fn card(&self, i: usize, epoch: u64, front: &[u8], n: usize) -> Vec<u8> {
        let records = self.records(i, epoch - 1).await;
        let record = records.values().find(|record| record[0] == 1).expect("a card");
        let list = &record[1 + front.len()..][..list::size(n, quorum(n))];
        [front.to_vec(), list::shorten(n, quorum(n), faults(n) + 1, list).unwrap()].concat()
    }

    /// Hands in the change to `names`, where each of `fresh` offers a new key.
    pub async fn change(&self, names: &[usize], fresh: &[usize], approvers: &[usize]) {
        let mut entries = Vec::new();
        for i in names {
            let key = if fresh.contains(i) { self.node(*i).offer().await } else { None };
            entries.push((self.ids[*i].clone(), key));
        }
        let change = Change { sequence: 1, names: Map::from_iter_dedup(entries) };
        let mut approvals = Vec::new();
        for i in approvers {
            approvals.extend(self.node(*i).approve(change.clone()).await);
        }
        assert!(self.node(approvers[0]).submit(change, approvals).await);
    }

    pub async fn assert_none_blocked(&self) {
        assert!(self.oracle.blocked().await.expect("the network runs").is_empty());
    }
}
