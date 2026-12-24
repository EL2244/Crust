//! The actor that prepares the session of the next epoch on a channel of its own, keeps it on disk, and spreads
//! cards and calls to retire.

pub(crate) mod rules;
mod run;
pub mod wire;

use crate::desk::{Desk, Request};
use crate::ext::Spread;
use crate::locks::{members, note};
use bytes::Bytes;
use chain_scheme::{Backend, Party};
use commonware_cryptography::PublicKey;
use commonware_macros::{select, select_loop};
use commonware_p2p::{Blocker, Receiver, Recipients, Sender};
use commonware_parallel::Strategy;
use commonware_runtime::{Blob, Clock, Error, Handle, ReadOptions, Spawner, Storage, WriteOptions};
use commonware_utils::{Participant, SystemTimeExt, channel::mpsc, sync::Mutex};
use freshet::prepare::{Group, Shape, party::Finished};
use freshet::{Setting, Table, members::retirement, stored};
use rand_core::CryptoRng;
use rules::{Calls, Erasure, Gate, Plan, Route, coordinator, name, route, surplus};
use run::{Busy, Letter, Out, Side};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::{Arc, atomic::Ordering::SeqCst};
use std::time::{Duration, UNIX_EPOCH};
use tracing::warn;
pub use wire::MAX_MESSAGE;
use wire::*;
use zeroize::{Zeroize, Zeroizing};

/// The settings. All members use the same views, spares, deployment and patience.
#[derive(Clone)]
pub struct Config<S> {
    /// The views of a session, from view 1 on. A committee of N gets no session if they are fewer than 4N.
    pub views: usize,
    /// Spare nonce lots of a dealer, and spare lots for each key.
    pub spares: (usize, usize),
    /// The domain of the deployment, which is hashed to the seed of the matrix. It is drawn once, and not by the
    /// adversary.
    pub deployment: [u8; 32],
    /// A secret of the node that enters each draw.
    pub lasting: Arc<Zeroizing<[u8; 32]>>,
    pub partition: String,
    /// The time after which the next member coordinates, and a member's part in a try ends. It exceeds a whole try
    /// plus one and a half times the spread of the times at which members enter an epoch.
    pub patience: Duration,
    /// The time that a step waits for late messages. It exceeds a member's longest step and that spread.
    pub wait: Duration,
    /// Bytes per millisecond on the channel.
    pub rate: u64,
    pub strategy: S,
}

/// The epoch for which the node prepares.
struct Next<P: PublicKey, B: Backend> {
    party: Party<P, B>,
    plan: Plan,
}

/// The try that runs.
struct Run {
    gate: Gate,
    member: mpsc::UnboundedSender<Letter>,
    lead: Option<mpsc::UnboundedSender<Letter>>,
    tasks: Vec<Handle<Option<()>>>,
}

impl Drop for Run {
    fn drop(&mut self) {
        self.tasks.iter().for_each(Handle::abort);
    }
}

/// The epoch that runs on a session.
struct Running<P: PublicKey, B: Backend> {
    party: Party<P, B>,
    epoch: u64,
    calls: Calls,
    /// When the own call is sent again.
    repeat: Option<u64>,
}

struct Actor<E, P: PublicKey, B: Backend, S, K> {
    context: E,
    config: Config<S>,
    blocker: K,
    desk: Desk,
    out: mpsc::UnboundedSender<(Head, Out)>,
    outs: mpsc::UnboundedReceiver<(Head, Out)>,
    busy: (Busy, mpsc::UnboundedReceiver<()>),
    next: Option<Next<P, B>>,
    run: Option<Run>,
    running: Option<Running<P, B>>,
    /// The members of the term of the last request, to whom the pipe sends.
    peers: Vec<P>,
    domain: Option<chain_core::Digest>,
    pipe: Pipe,
    arrivals: BTreeMap<P, Arrivals>,
    /// The last invitation and the last call to retire from each peer that came before their time.
    early: BTreeMap<(P, u8), Vec<u8>>,
    barred: Arc<Mutex<BTreeSet<u8>>>,
}

/// Whether a stored holding loads for the party that it names. The node's own place is compared when it enters the
/// epoch, so the load erases no whole file of another member.
fn whole(table: &Table, holding: &[u8]) -> bool {
    holding.first().is_some_and(|named| stored::load(table, usize::from(*named), holding).is_ok())
}

fn term<P: PublicKey, B: Backend>(party: &Party<P, B>) -> [u8; 8] {
    std::array::from_fn(|i| party.voters().domain()[i])
}

/// Starts the actor.
pub fn start<E, P, B, S>(
    context: E,
    config: Config<S>,
    blocker: impl Blocker<PublicKey = P>,
    (mut sender, mut receiver): (impl Sender<PublicKey = P>, impl Receiver<PublicKey = P>),
    desk: Desk,
    mut requests: mpsc::UnboundedReceiver<Request<P, B>>,
) -> Handle<()>
where
    E: Clock + Spawner + Storage + CryptoRng,
    P: PublicKey,
    B: Backend,
    S: Strategy,
{
    let (spares, times) = (config.spares.0.min(config.spares.1), config.wait < config.patience);
    assert!(config.views > 0 && spares > 0 && config.rate > 0 && times, "the settings fit");
    context.spawn(move |context| async move {
        let mut actor = Actor::new(context, config, blocker, desk);
        select_loop! {
            actor.context,
            on_start => {
                actor.tick();
                let (now, peers) = (actor.now(), &actor.peers);
                actor.pipe.pump(now, actor.config.rate, actor.config.wait.as_millis() as u64, |to, piece| {
                    let piece = Bytes::from_owner(Zeroizing::new(piece));
                    // After a fault in signing, nothing more leaves.
                    let Some(peer) = peers.get(to).filter(|_| !B::faulted().load(SeqCst)) else { return true };
                    !sender.send(Recipients::One(peer.clone()), piece, false).is_empty()
                });
                let wake = UNIX_EPOCH + Duration::from_millis(now + if actor.pipe.is_empty() { 100 } else { 2 });
            },
            on_stopped => {},
            Some(request) = requests.recv() else break => actor.request(request).await,
            Some((head, out)) = actor.outs.recv() else break => actor.emit(head, out).await,
            Ok((peer, message)) = receiver.recv() else break => actor.message(peer, message.as_ref()),
            _ = actor.context.sleep_until(wake) => {},
        }
    })
}

impl<E, P, B, S, K> Actor<E, P, B, S, K>
where
    E: Clock + Spawner + Storage + CryptoRng,
    P: PublicKey,
    B: Backend,
    S: Strategy,
    K: Blocker<PublicKey = P>,
{
    fn new(context: E, config: Config<S>, blocker: K, desk: Desk) -> Self {
        let (out, outs) = mpsc::unbounded_channel();
        Actor {
            context,
            config,
            blocker,
            desk,
            out,
            outs,
            busy: mpsc::unbounded_channel(),
            next: None,
            run: None,
            running: None,
            peers: Vec::new(),
            domain: None,
            pipe: Pipe::default(),
            arrivals: BTreeMap::new(),
            early: BTreeMap::new(),
            barred: Arc::default(),
        }
    }

    fn now(&self) -> u64 {
        self.context.current().epoch_millis()
    }

    /// Waits until the member's parts in ended tries and their steps are gone, and drops what they have put out.
    async fn idle(&mut self) {
        let (busy, mut idle) = std::mem::replace(&mut self.busy, mpsc::unbounded_channel());
        drop(busy);
        idle.recv().await;
        while self.outs.try_recv().is_ok() {}
    }

    fn stop(&mut self) {
        self.run = None;
        self.arrivals.clear();
        self.pipe.drop_run();
    }

    /// Takes the members of this term as the peers.
    fn meet(&mut self, party: &Party<P, B>) {
        let peers: Vec<P> = party.voters().participants().iter().cloned().collect();
        if self.domain.replace(*party.voters().domain()) != self.domain {
            self.stop();
            self.pipe.clear();
            (self.next, self.running, self.barred) = (None, None, Arc::default());
        }
        self.peers = peers;
    }

    fn next(&self, party: Party<P, B>, epoch: u64) -> Option<Next<P, B>> {
        let me = party.me()?.signer()?.into();
        let (domain, committee) = (party.voters().domain(), party.voters().committee());
        let setting = Setting::new(committee.size()).ok()?;
        let group = Group::new(&setting, members(&setting, committee, domain)?, &self.config.deployment);
        let (views, (spare_nonces, spare_keys)) = (self.config.views, self.config.spares);
        let shape = Shape::new(&note(domain, epoch), 1, views, setting.span.min(views));
        let shape = Shape { spare_nonces, spare_keys, ..shape };
        if views < 4 * setting.n || shape.fits(&group).is_err() {
            warn!(epoch, views, members = setting.n, "no session fits these settings");
            return None;
        }
        let (group, shape, began) = (Arc::new(group), Arc::new(shape), self.now());
        let (term, carded) = (term(&party), BTreeSet::new());
        Some(Next {
            party,
            plan: Plan { me, term, epoch, group, shape, began, tried: 0, carded, recorded: None },
        })
    }

    async fn request(&mut self, request: Request<P, B>) {
        match request {
            Request::Load(n, reply) => {
                self.load(n).await;
                let _ = reply.send(());
            }
            Request::Begin { party, epoch } => {
                self.meet(&party);
                let runs = self.running.as_ref().map(|running| (running.epoch, running.calls.tab));
                self.erase(Erasure::begin(epoch, runs)).await;
                if self.next.as_ref().is_none_or(|next| next.plan.epoch != epoch) {
                    self.stop();
                    self.next = self.next(party, epoch);
                }
            }
            Request::Recorded { epoch, tab } => {
                if let Some(next) = self.next.as_mut().filter(|next| next.plan.epoch == epoch) {
                    next.plan.record(&tab);
                }
                self.erase(Erasure::recorded(epoch, &tab)).await;
            }
            Request::Running { party, epoch, tab } => {
                self.meet(&party);
                self.erase(Erasure::running(epoch, &tab)).await;
                let calls = Calls { tab, calls: BTreeMap::new() };
                self.running = Some(Running { party, epoch, calls, repeat: None });
            }
            Request::Retire { epoch } => {
                if let Some(running) =
                    self.running.as_mut().filter(|r| r.epoch == epoch && r.repeat.is_none())
                    && let Some((me, call)) = running.party.sign(&retirement(&running.calls.tab))
                {
                    running.calls.calls.insert(me.into(), call);
                    running.repeat = Some(0);
                    self.retired();
                }
            }
            Request::Retired { epoch } => {
                self.running.take_if(|running| running.epoch == epoch);
                self.pipe.drop_calls();
            }
            Request::Erase { below, above } => {
                if self.next.take_if(|next| next.plan.epoch < below).is_some() {
                    self.stop();
                }
                self.running.take_if(|running| running.epoch < below);
                self.early
                    .retain(|_, message| Head::read(message).is_some_and(|piece| piece.0.epoch >= below));
                self.erase(Erasure::below(below)).await;
                self.erase(Erasure::above(above)).await;
                let mut desk = self.desk.lock();
                desk.cards.retain(|epoch, _| *epoch >= below);
                desk.retirements.retain(|epoch, _| *epoch >= below);
            }
            Request::Halt(reply) => {
                self.stop();
                (self.next, self.running) = (None, None);
                self.erase(Erasure::all()).await;
                self.idle().await;
                let _ = reply.send(());
            }
        }
        self.replay();
    }

    fn replay(&mut self) {
        for ((peer, _), message) in std::mem::take(&mut self.early) {
            self.message(peer, &message);
        }
    }

    /// The time and the patience, in milliseconds.
    fn times(&self) -> (u64, u64) {
        (self.now(), self.config.patience.as_millis() as u64)
    }

    /// Starts the own try, takes invitations whose time has come, and repeats the own call to retire.
    fn tick(&mut self) {
        if let Some(Next { plan, .. }) = &self.next
            && !self.desk.lock().cards.contains_key(&plan.epoch)
        {
            let (now, patience) = self.times();
            let due = plan.due(now, patience);
            let mine = coordinator(plan.epoch, due, self.peers.len()) == plan.me;
            if due >= plan.tried && mine {
                self.begin(due);
            } else if due >= plan.tried {
                self.replay();
            }
        }
        let now = self.now();
        if let Some(running) = self.running.as_mut().filter(|r| r.repeat.is_some_and(|at| at <= now))
            && let Some(me) = running.party.me().and_then(|me| me.signer()).map(usize::from)
        {
            running.repeat = Some(now + self.config.wait.as_millis() as u64);
            let head =
                Head { term: term(&running.party), epoch: running.epoch, attempt: 0, kind: RETIRE, about: 0 };
            let call = Bytes::copy_from_slice(running.calls.calls[&me].as_ref());
            self.pipe.drop_calls();
            (0..self.peers.len()).filter(|i| *i != me).for_each(|i| self.pipe.put(i, head, call.clone()));
        }
    }

    /// Ends the running try, and begins this one.
    fn begin(&mut self, attempt: usize) {
        self.stop();
        let Some(Next { party, plan: next }) = &mut self.next else { return };
        next.tried = attempt + 1;
        let head = Head { term: next.term, epoch: next.epoch, attempt: attempt as u8, kind: 0, about: 0 };
        let coordinator = coordinator(next.epoch, attempt, self.peers.len());
        let side = |context, busy| {
            let ((mail, inbox), out) = (mpsc::unbounded_channel(), self.out.clone());
            let side = Side {
                context,
                party: party.clone(),
                strategy: self.config.strategy.clone(),
                group: next.group.clone(),
                shape: Arc::new(Shape { attempt: head.attempt, ..Shape::clone(&next.shape) }),
                me: next.me,
                coordinator,
                wait: self.config.wait,
                rate: self.config.rate,
                lasting: self.config.lasting.clone(),
                barred: self.barred.clone(),
                out: Box::new(move |item| drop(out.send((head, item)))),
                inbox,
                held: BTreeMap::new(),
                heard: BTreeSet::new(),
                busy,
            };
            (mail, side)
        };
        let (member, part) = side(self.context.child("member"), Some(self.busy.0.clone()));
        let patience = self.config.patience;
        // A member that is left out hears nothing more, so its part ends once a try must be over. A step that is
        // under way keeps its secrets until it returns.
        let mut tasks = vec![self.context.child("member_task").spawn(move |context| async move {
            select! {
                done = part.member() => done,
                _ = context.sleep(patience) => None,
            }
        })];
        let lead = (coordinator == next.me).then(|| {
            let (lead, part) = side(self.context.child("lead"), None);
            tasks.push(self.context.child("lead_task").spawn(|_| part.lead()));
            lead
        });
        self.run = Some(Run { gate: Gate::new(head, coordinator), member, lead, tasks });
    }

    async fn emit(&mut self, head: Head, out: Out) {
        let (Some(run), Some(next)) = (self.run.as_mut().filter(|run| run.gate.head == head), &self.next)
        else {
            return;
        };
        match out {
            Out::Send(to, kind, about, body) => {
                let me = next.plan.me;
                run.gate.ask(&to, kind, &body);
                let head = Head { kind, about, ..head };
                to.iter().filter(|i| **i != me).for_each(|i| self.pipe.put(*i, head, body.clone()));
                if to.contains(&me) {
                    self.deliver(me, head, body.to_vec());
                }
            }
            Out::Backlog(reply) => drop(reply.send(self.pipe.backlog())),
            Out::Keep(done, _) if !next.plan.keeps(&done.table.tab) => self.stop(),
            Out::Keep(done, stored) => {
                self.keep(head.epoch, *done).await;
                let _ = stored.send(());
            }
        }
    }

    fn message(&mut self, peer: P, message: &[u8]) {
        let Some((head, total, at, data)) = Head::read(message) else {
            commonware_p2p::block!(self.blocker, peer, "malformed piece");
            return;
        };
        let from = self.peers.iter().position(|known| *known == peer);
        let (plan, gate) =
            (self.next.as_ref().map(|next| &next.plan), self.run.as_ref().map(|run| &run.gate));
        let carded = head.kind == INVITE && self.desk.lock().cards.contains_key(&head.epoch);
        match (route(plan, gate, (from, self.peers.len()), &head, total, carded, self.times()), from) {
            (Route::Early, _) => drop(self.early.insert((peer, head.kind), message.to_vec())),
            (Route::Call, Some(from)) => self.call(peer, from, head, message, data),
            (Route::Begin, _) => self.begin(head.attempt.into()),
            (Route::Take, Some(from)) => {
                if let Some(body) = self.arrivals.entry(peer).or_default().take(head, total, at, data) {
                    self.deliver(from, head, body);
                }
            }
            _ => {}
        }
    }

    fn deliver(&mut self, from: usize, head: Head, body: Vec<u8>) {
        if head.kind == CARD {
            return self.card(from, body);
        }
        let Some(run) = &mut self.run else { return };
        run.gate.see(from, &head);
        let replies = (REPLY..PARCEL).contains(&head.kind);
        if let Some(mail) = if replies { run.lead.as_ref() } else { Some(&run.member) } {
            let _ = mail.send((from, head.kind, head.about, body.into()));
        }
    }

    /// Takes a card with the terms of this session and a quorum of vouches.
    fn card(&mut self, from: usize, bytes: Vec<u8>) {
        let Some(Next { party, plan }) = &mut self.next else { return };
        if plan.card(&Spread(party, &self.config.strategy), from, &bytes) {
            self.desk.lock().cards.entry(plan.epoch).or_insert(bytes.into());
        }
    }

    /// Takes a member's call to retire the running session.
    fn call(&mut self, peer: P, from: usize, head: Head, message: &[u8], data: &[u8]) {
        let named = |r: &&mut Running<P, B>| (term(&r.party), r.epoch) == (head.term, head.epoch);
        let Some(running) = self.running.as_mut().filter(named) else {
            self.early.insert((peer, RETIRE), message.to_vec());
            return;
        };
        let Some(passes) = running.calls.take(&running.party, from, data) else { return };
        if !passes {
            commonware_p2p::block!(self.blocker, peer, "false call to retire");
        }
        self.retired();
    }

    fn retired(&mut self) {
        let Some(running) = &self.running else { return };
        let calls = running.calls.calls.iter().map(|(i, call)| (Participant::from_usize(*i), call.clone()));
        let count = chain_core::committee::faults(self.peers.len()) + 1;
        if let Ok(list) = running.party.voters().assemble(count, calls) {
            self.desk.lock().retirements.entry(running.epoch).or_insert(list);
        }
    }

    /// Writes table and holding, and drops another session if need be.
    async fn keep(&mut self, epoch: u64, done: Finished) {
        let holding = stored::seal(&done);
        let bytes = rules::file(done.table.bytes(), &holding);
        let opened = self.context.open(&self.config.partition, &name(epoch, &done.table.tab)).await;
        let blob = opened.expect("the file opens").0;
        blob.write_at(0, Bytes::from_owner(bytes), WriteOptions::default())
            .await
            .expect("the file is written");
        blob.sync().await.expect("the file syncs");
        let surplus = {
            let mut desk = self.desk.lock();
            let card = desk.cards.get(&epoch).cloned();
            let kept = desk.kept.entry(epoch).or_default();
            kept.push((Arc::new(done.table), holding));
            surplus(kept, card.as_ref()).map(|at| name(epoch, &kept[at].0.tab))
        };
        self.erase(Erasure::One(surplus.unwrap_or_default())).await;
    }

    async fn names(&mut self) -> Vec<Vec<u8>> {
        match self.context.scan(&self.config.partition).await {
            Err(Error::PartitionMissing(_)) => Vec::new(),
            names => names.expect("the partition is read"),
        }
    }

    /// Reads the stored sessions. A file that is not whole is erased before anything shows the refusal.
    async fn load(&mut self, n: usize) {
        for file in self.names().await {
            let (blob, len) = self.context.open(&self.config.partition, &file).await.expect("the file opens");
            let read = blob.read_at(0, len as usize, ReadOptions::default()).await.expect("the file is read");
            let mut read = read.coalesce();
            let bytes = Zeroizing::new(read.as_ref().to_vec());
            read.as_mut().zeroize();
            drop(blob);
            match rules::read(n, &file, &bytes).filter(|found| whole(&found.1, &found.2)) {
                Some((epoch, table, holding)) => {
                    self.desk.lock().kept.entry(epoch).or_default().push((Arc::new(table), holding));
                }
                None => {
                    self.remove(&file).await;
                    warn!(?file, "a stored session did not load and is erased");
                }
            }
        }
    }

    /// Overwrites and removes a file.
    async fn remove(&mut self, file: &[u8]) {
        let (blob, len) = self.context.open(&self.config.partition, file).await.expect("the file opens");
        blob.write_at(0, vec![0; len as usize], WriteOptions::default()).await.expect("the file is written");
        blob.sync().await.expect("the file syncs");
        drop(blob);
        self.context.remove(&self.config.partition, Some(file)).await.expect("the file is removed");
    }

    /// Overwrites and removes the files that the rule takes, and drops their sessions.
    async fn erase(&mut self, rule: Erasure) {
        for (epoch, kept) in &mut self.desk.lock().kept {
            kept.retain(|(table, _)| !rule.takes(&name(*epoch, &table.tab)));
        }
        self.desk.lock().kept.retain(|_, kept| !kept.is_empty());
        for file in self.names().await {
            if rule.takes(&file) {
                self.remove(&file).await;
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::faults::net::Net;
    use chain_scheme::Plain;
    use commonware_runtime::{Runner as _, Supervisor as _, deterministic::Runner};
    use commonware_utils::channel::oneshot::{self, error::TryRecvError};

    #[test]
    fn a_halt_erases_before_it_waits() {
        Runner::default().start(|context| async move {
            let net = Net::new(context, 4).await;
            let config = Config { partition: "halt".into(), ..net.config.clone() };
            let blocker = net.oracle.control(net.who[0].clone());
            let mut actor =
                Actor::<_, _, Plain, _, _>::new(net.context.child("actor"), config, blocker, Desk::default());
            drop(net.context.open("halt", &[7; 72]).await.unwrap());
            let (step, (reply, mut done)) = (actor.busy.0.clone(), oneshot::channel());
            let mut halts = Box::pin(actor.request(Request::Halt(reply)));
            select! {
                _ = &mut halts => panic!("the halt waits"),
                _ = net.context.sleep(Duration::from_secs(1)) => {},
            }
            assert!(net.context.scan("halt").await.unwrap().is_empty());
            assert_eq!(done.try_recv(), Err(TryRecvError::Empty));
            drop(step);
            halts.await;
            assert_eq!(done.try_recv(), Ok(()));
        });
    }

    #[test]
    fn a_halt_drops_what_the_tasks_have_put_out() {
        Runner::default().start(|context| async move {
            let net = Net::new(context, 4).await;
            let config = Config { partition: "halt".into(), ..net.config.clone() };
            let blocker = net.oracle.control(net.who[0].clone());
            let mut actor =
                Actor::<_, _, Plain, _, _>::new(net.context.child("actor"), config, blocker, Desk::default());
            let (reply, mut waits) = oneshot::channel();
            let head = Head { term: [0; 8], epoch: 1, attempt: 0, kind: 0, about: 0 };
            assert!(actor.out.send((head, Out::Backlog(reply))).is_ok());
            actor.request(Request::Halt(oneshot::channel().0)).await;
            assert_eq!(waits.try_recv(), Err(TryRecvError::Closed));
        });
    }
}
