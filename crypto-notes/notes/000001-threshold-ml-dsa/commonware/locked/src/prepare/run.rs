//! One try at a session: the member's steps and the coordinator's, each as a task that reads its mail in order.

use super::rules::{fair, fetches};
use super::wire::*;
use crate::locks::Unwinds;
use bytes::Bytes;
use chain_scheme::{Backend, Party};
use commonware_cryptography::PublicKey;
use commonware_macros::select;
use commonware_parallel::Strategy;
use commonware_runtime::{Clock, Spawner};
use commonware_utils::channel::{mpsc, oneshot};
use commonware_utils::sync::Mutex;
use freshet::Abort;
use freshet::prepare::coordinator::{Checking, Fault, card, lives, relay};
use freshet::prepare::party::{Finished, MISSING, hello};
use freshet::prepare::{Group, Shape, deal, label};
use rand_core::CryptoRng;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::atomic::{AtomicBool, Ordering::SeqCst};
use std::{fmt::Debug, sync::Arc, time::Duration, time::SystemTime};
use tracing::warn;
use zeroize::Zeroizing;

/// Bytes that are wiped when they are dropped. Replies hold seeds and shares, and may never leave.
pub type Wiped = Zeroizing<Vec<u8>>;

/// A whole message: sender, kind, the member that it is about, and the bytes.
pub type Letter = (usize, u8, u8, Wiped);

/// A member's task and its running step each hold one, so the other end closes once both are gone.
pub type Busy = mpsc::UnboundedSender<()>;

/// What a task asks of the actor.
pub enum Out {
    Send(Vec<usize>, u8, u8, Bytes),
    /// Give the bytes that wait to be sent.
    Backlog(oneshot::Sender<usize>),
    /// Store this, then reply.
    Keep(Box<Finished>, oneshot::Sender<()>),
}

/// The messages in turn, so that each is freed once it is read.
fn each(mut all: Zeroizing<Vec<Vec<u8>>>) -> impl Iterator<Item = Wiped> {
    (0..all.len()).map(move |i| Wiped::new(std::mem::take(&mut all[i])))
}

/// The result of a step, or a line on the refusal that ends the try.
fn passed<T>(step: Result<T, impl Debug>) -> Option<T> {
    step.inspect_err(|why| warn!(?why, "a try ends")).ok()
}

/// Runs the one-time seal unless a fault is marked. Its `Abort::Signature` sets the mark, and so does its panic.
fn sealed<T>(faulted: &AtomicBool, seal: impl FnOnce() -> Result<T, Abort>) -> Result<T, Abort> {
    if faulted.load(SeqCst) {
        return Err(Abort::Signature);
    }
    let _unwinds = Unwinds(faulted);
    seal().inspect_err(|why| {
        faulted.fetch_or(*why == Abort::Signature, SeqCst);
    })
}

/// What both tasks of a try hold.
pub struct Side<E, P: PublicKey, B: Backend, S> {
    pub context: E,
    pub party: Party<P, B>,
    pub strategy: S,
    pub group: Arc<Group>,
    pub shape: Arc<Shape>,
    pub me: usize,
    pub coordinator: usize,
    pub wait: Duration,
    pub rate: u64,
    pub lasting: Arc<Zeroizing<[u8; 32]>>,
    /// The members that this node has caught in the term, by their numbers from 1.
    pub barred: Arc<Mutex<BTreeSet<u8>>>,
    pub out: Box<dyn Fn(Out) + Send + Sync>,
    pub inbox: mpsc::UnboundedReceiver<Letter>,
    pub held: BTreeMap<(u8, usize, u8), Wiped>,
    /// The members heard since the last round closed.
    pub heard: BTreeSet<usize>,
    /// The member's part has one. It is the last field, so it is dropped last.
    pub busy: Option<Busy>,
}

impl<E: Clock + Spawner + CryptoRng, P: PublicKey, B: Backend, S: Strategy> Side<E, P, B, S> {
    fn send(&self, to: impl IntoIterator<Item = usize>, kind: u8, about: usize, body: impl Into<Wiped>) {
        (self.out)(Out::Send(to.into_iter().collect(), kind, about as u8, Bytes::from_owner(body.into())));
    }

    fn reply(&self, kind: u8, body: impl Into<Wiped>) {
        self.send([self.coordinator], REPLY + kind, 0, body);
    }

    /// A seed on the heap, so that a move leaves no copy.
    fn seed(&mut self) -> Box<Zeroizing<[u8; 64]>> {
        let mut seed = Box::new(Zeroizing::new([0; 64]));
        self.context.fill_bytes(&mut seed[..]);
        seed
    }

    fn has(&self, kind: u8, from: usize, about: usize) -> bool {
        self.held.contains_key(&(kind, from, about as u8))
    }

    fn take(&mut self, kind: u8, from: usize, about: usize) -> Option<Wiped> {
        self.held.remove(&(kind, from, about as u8))
    }

    /// What each member has sent of this kind, or nothing.
    fn take_all(&mut self, kind: u8) -> Zeroizing<Vec<Vec<u8>>> {
        let all = 0..self.group.setting.n;
        let body = |i| self.take(kind, i, 0).map_or(Vec::new(), |mut body| std::mem::take(&mut *body));
        all.map(body).collect::<Vec<_>>().into()
    }

    /// Reads mail until the test passes or the time has come.
    async fn until(&mut self, end: Option<SystemTime>, done: impl Fn(&Self) -> bool) -> Option<()> {
        while !done(self) {
            let (from, kind, about, body) = match end {
                None => self.inbox.recv().await?,
                Some(end) => select! {
                    letter = self.inbox.recv() => letter?,
                    _ = self.context.sleep_until(end) => return Some(()),
                },
            };
            self.heard.insert(from);
            self.held.insert((kind, from, about), body);
        }
        Some(())
    }

    /// Runs a long computation off this task. It runs to its end, also if the task is gone.
    async fn work<T: Send + 'static>(
        &self,
        call: impl FnOnce(&Group, &S) -> T + Send + 'static,
    ) -> Option<T> {
        let (group, strategy) = (self.group.clone(), self.strategy.clone());
        // A pair drops its parts in order, so the mark of work outlasts the call and its result.
        let work = (call, self.busy.clone());
        let task = move |_| async move {
            let work = work;
            (work.0(&group, &strategy), work.1)
        };
        Some(self.context.child("work").shared(true).spawn(task).await.ok()?.0)
    }

    async fn request(&mut self, kind: u8) -> Option<Wiped> {
        let from = self.coordinator;
        self.until(None, |side| side.has(kind, from, 0)).await?;
        self.take(kind, from, 0)
    }

    /// The request of this kind. Before it may come one of another kind, which is given first.
    async fn either(&mut self, first: u8, kind: u8) -> Option<(u8, Wiped)> {
        let from = self.coordinator;
        self.until(None, |side| side.has(first, from, 0) || side.has(kind, from, 0)).await?;
        self.take(first, from, 0)
            .map(|body| (first, body))
            .or_else(|| Some((kind, self.take(kind, from, 0)?)))
    }

    fn signed(&self, body: &[u8]) -> Option<Vec<u8>> {
        Some(self.party.sign(body)?.1.as_ref().to_vec())
    }

    /// The member's part. It ends at the first refusal.
    pub async fn member(mut self) -> Option<()> {
        let (n, me, front) = (self.group.setting.n, self.me, self.shape.front_len(&self.group));
        let (seed, lasting) = (self.seed(), self.lasting.clone());
        let (p, life) = passed(self.work(move |g, _| hello(g, me + 1, &seed, &lasting)).await?)?;
        self.reply(INVITE, life.clone());

        let request = self.request(JOIN).await?;
        let sid = label::session(&self.group.name(), &request, &self.shape.encode());
        let (seed, lasting, shape) = (self.seed(), self.lasting.clone(), self.shape.clone());
        let (p, keys, body) =
            passed(self.work(move |g, _| p.join(g, &shape, &request, &seed, &lasting)).await?)?;
        self.reply(JOIN, [keys, self.signed(&body)?].concat());

        let request = self.request(DEAL).await?;
        let (seed, lasting) = (self.seed(), self.lasting.clone());
        let dealt = self.work(move |g, _| {
            let drawn = p.draw(g, &request, &seed, &lasting)?;
            #[cfg(test)]
            let drawn = crate::faults::move_slots(g, me, drawn);
            sealed(B::faulted(), || {
                let made = drawn.seal(g)?;
                #[cfg(test)]
                let made = crate::faults::spoil(g, made);
                // The seal leaves only if it passes the test that its receivers make.
                let passes = deal::sealed(g, &sid, me + 1, &life, &made.1.front);
                if passes { Ok(made) } else { Err(Abort::Signature) }
            })
        });
        let (mut p, deal) = passed(dealt.await?)?;
        // The reply leaves last, so that the coordinator lists a front only after its own parcel.
        for (l, parcel) in deal.parcels.iter().enumerate().filter(|(_, parcel)| !parcel.is_empty()) {
            self.send([l], PARCEL, 0, [&deal.front[..], parcel].concat());
        }
        self.reply(DEAL, [&deal.front[..], &deal.back].concat());

        // A dealing counts only with the front that the coordinator lists, so that all read one header.
        let list = self.request(LIST).await.filter(|list| list.len() == DIGEST * n)?;
        let listed = |i: usize| &list[DIGEST * i..DIGEST * (i + 1)];
        let mut lacking: Vec<usize> = (0..n).filter(|i| *i != me && listed(*i) != [0; DIGEST]).collect();
        for (kind, from) in [(PARCEL, None), (RELAY, Some(self.coordinator))] {
            let place = |i: usize| (from.unwrap_or(i), if from.is_some() { i } else { 0 });
            let end = self.context.current() + self.wait;
            self.until(Some(end), |side| lacking.iter().all(|i| side.has(kind, place(*i).0, place(*i).1)))
                .await?;
            for i in std::mem::take(&mut lacking) {
                let body = self.take(kind, place(i).0, place(i).1).unwrap_or_default();
                let mut verdict = MISSING;
                if body.len() > front && digest(FRONT, &body[..front]) == listed(i) {
                    let take = move |g: &Group, _: &S| (p.take(g, i + 1, &body[..front], &body[front..]), p);
                    let (found, back) = self.work(take).await?;
                    (verdict, p) = (passed(found)?, back);
                }
                lacking.extend((verdict == MISSING).then_some(i));
            }
            if from.is_none() {
                self.reply(LIST, lacking.iter().map(|i| *i as u8).collect::<Vec<_>>());
                let (kind, mut named) = self.either(FETCH, CHECK).await?;
                if kind == FETCH {
                    passed(if fair(&named, self.group.setting.f) {
                        Ok(())
                    } else {
                        Err("too long a fetch")
                    })?;
                    for l in named.iter().map(|l| usize::from(*l)).filter(|l| *l < n) {
                        self.send([self.coordinator], SUPPLY, l, deal.parcels[l].clone());
                    }
                    named = self.request(CHECK).await?;
                }
                lacking.retain(|i| named.contains(&(*i as u8)));
            }
        }
        drop(deal);
        let (p, verdicts) = p.check();
        self.reply(CHECK, verdicts);

        let request = self.request(ECHO).await?;
        let (p, tags) = passed(p.echo(&self.group, &request))?;
        self.reply(ECHO, tags);

        let request = self.request(SPARES).await?;
        let step = move |g: &Group, _: &S| {
            p.spares(g, &request).map(|(p, shares, columns)| (p, Wiped::new(shares), columns))
        };
        let (mut p, shares, columns) = passed(self.work(step).await?)?;
        self.reply(SPARES, shares);
        for (j, column) in columns.into_iter().enumerate().filter(|(_, column)| !column.is_empty()) {
            self.send([j], COLUMN, 0, column);
        }

        let (kind, mut request) = self.either(SHOW, PLAN).await?;
        if kind == SHOW {
            let (shown, back) = self.work(move |g, _| (p.show(g, &request).map(Wiped::new), p)).await?;
            self.reply(SHOW, passed(shown)?);
            (p, request) = (back, self.request(PLAN).await?);
        }
        let (p, tags) = passed(p.echo(&self.group, &request))?;
        self.reply(PLAN, tags);

        let request = self.request(OPEN).await?;
        let step = move |g: &Group, _: &S| p.open(g, &request).map(|(p, shares)| (p, Wiped::new(shares)));
        let (p, shares) = passed(self.work(step).await?)?;
        self.reply(OPEN, shares);

        let request = self.request(TABLE).await?;
        let columns = self.take_all(COLUMN);
        let (seed, lasting) = (self.seed(), self.lasting.clone());
        let done = passed(self.work(move |g, _| p.vouch(g, &request, &columns, &seed, &lasting)).await?)?;
        let (body, (stored, kept)) = (done.body.clone(), oneshot::channel());
        (self.out)(Out::Keep(Box::new(done), stored));
        kept.await.ok()?;
        self.reply(TABLE, self.signed(&body)?);
        Some(())
    }

    /// The time that these bytes, and those that wait to be sent, take at the set pace.
    async fn passage(&self, bytes: usize) -> Option<Duration> {
        let (reply, backlog) = oneshot::channel();
        (self.out)(Out::Backlog(reply));
        Some(Duration::from_millis((bytes + backlog.await.ok()?) as u64 / self.rate.max(1)))
    }

    /// The replies to a request. After a quorum it waits for the members that have replied since the round before:
    /// until all requests can have left, then half as long again, and two set waits at least, since a member may
    /// itself wait for parcels. Each missing reply to the check may carry f parcels, whose passage is added.
    async fn gather(&mut self, kind: u8, prompt: &mut [bool]) -> Option<Zeroizing<Vec<Vec<u8>>>> {
        let (n, t, start) = (self.group.setting.n, self.group.setting.t, self.context.current());
        self.until(None, |side| (0..n).filter(|i| side.has(REPLY + kind, *i, 0)).count() >= t).await?;
        std::mem::take(&mut self.heard).into_iter().for_each(|i| prompt[i] = true);
        let now = self.context.current() + self.passage(0).await?;
        let mut end = now + (self.wait * 2).max(now.duration_since(start).unwrap_or_default() / 2);
        if kind == CHECK {
            let missing = (0..n).filter(|i| prompt[*i] && !self.has(REPLY + kind, *i, 0)).count();
            let bytes = missing * longest(&self.group, &self.shape, REPLY + kind);
            end += Duration::from_millis(bytes as u64 / self.rate.max(1));
        }
        self.until(Some(end), |side| (0..n).all(|i| !prompt[i] || side.has(REPLY + kind, i, 0))).await?;
        (0..n).for_each(|i| prompt[i] = self.has(REPLY + kind, i, 0));
        self.heard.clear();
        Some(self.take_all(REPLY + kind))
    }

    async fn ask(
        &mut self,
        kind: u8,
        request: Vec<u8>,
        prompt: &mut [bool],
    ) -> Option<Zeroizing<Vec<Vec<u8>>>> {
        self.send(0..prompt.len(), kind, 0, request);
        self.gather(kind, prompt).await
    }

    async fn ask_each(
        &mut self,
        kind: u8,
        requests: Vec<Vec<u8>>,
        prompt: &mut [bool],
    ) -> Option<Zeroizing<Vec<Vec<u8>>>> {
        for (i, request) in requests.into_iter().enumerate() {
            self.send([i], kind, 0, request);
        }
        self.gather(kind, prompt).await
    }

    /// Fetches the parcels that receivers lack, and hands them on. It gives the dealers that each receiver may expect.
    async fn repair(&mut self, checking: &mut Checking, lacks: &[Vec<u8>]) -> Option<Vec<Vec<u8>>> {
        let (n, mut pairs) = (self.group.setting.n, Vec::new());
        for (i, missed) in fetches(checking, &self.group.setting, lacks).into_iter().enumerate() {
            pairs.extend(missed.iter().map(|l| (i, usize::from(*l))));
            if !missed.is_empty() {
                self.send([i], FETCH, 0, missed);
            }
        }
        let bytes = pairs.len() * longest(&self.group, &self.shape, SUPPLY);
        let end = self.context.current() + self.wait * 2 + self.passage(bytes).await?;
        self.until(Some(end), |side| pairs.iter().all(|(i, l)| side.has(SUPPLY, *i, *l))).await?;
        let mut expected = vec![Vec::new(); n];
        for (i, l) in pairs {
            let parcel = self.take(SUPPLY, i, l).unwrap_or_default();
            if checking.fits(&self.group, i + 1, l + 1, &parcel) {
                self.send([l], RELAY, i, [checking.front(i + 1), &parcel].concat());
                expected[l].push(i as u8);
            } else {
                checking.leave_out(i + 1);
            }
        }
        Some(expected)
    }

    /// The coordinator's part.
    pub async fn lead(mut self) -> Option<()> {
        let (n, front) = (self.group.setting.n, self.shape.front_len(&self.group));
        let prompt = &mut vec![true; n];
        let hellos = self.ask(INVITE, Vec::new(), prompt).await?;
        let listed = lives(&self.group, &hellos);
        let joins = self.ask(JOIN, listed.clone(), prompt).await?;
        let shape = self.shape.clone();
        let (mut checking, requests) =
            passed(self.work(move |g, _| Checking::new(g, &shape, &listed, &joins)).await?)?;
        let deals = self.ask_each(DEAL, requests, prompt).await?;
        let barred = self.barred.lock().clone();
        let mut checking = self
            .work(move |g, _| {
                for (i, deal) in
                    (1..).zip(each(deals)).filter(|(i, d)| d.len() > front && !barred.contains(i))
                {
                    checking.take(g, i.into(), &deal[..front], &deal[front..]);
                }
                checking
            })
            .await?;
        let named = |front: &[u8]| if front.is_empty() { [0; DIGEST] } else { digest(FRONT, front) };
        let list = (1..=n).flat_map(|i| named(checking.front(i))).collect();
        let lacks = self.ask(LIST, list, prompt).await?;
        let expected = self.repair(&mut checking, &lacks).await?;
        let verdicts = self.ask_each(CHECK, expected, prompt).await?;
        let mut salt = [0; 32];
        self.context.fill_bytes(&mut salt);
        let barred = self.barred.clone();
        let counted = self
            .work(move |g, _| {
                (1..).zip(each(verdicts)).for_each(|(l, verdicts)| checking.judge(g, l, &verdicts));
                barred.lock().extend(&checking.named);
                checking.count(g, &salt)
            })
            .await?;
        let (counted, request) = passed(counted)?;
        let echoes = self.ask(ECHO, request, prompt).await?;
        let shares = self.ask_each(SPARES, relay(&self.group, &echoes), prompt).await?;
        let (dealers, sent) =
            (counted.dealers().to_vec(), Vec::from_iter(shares.iter().map(|s| !s.is_empty())));
        let (seed, barred) = (self.seed(), self.barred.clone());
        let (mut judging, mut examined) = self
            .work(move |g, strategy| {
                let judging = passed(counted.spares(g, &shares, &seed))?;
                let examined = strategy.map_collect_vec(0..judging.dealers(), |j| judging.examine(g, j));
                barred.lock().extend(judging.named(&examined));
                Some((judging, examined))
            })
            .await??;
        // Each sender also shows for the dealers that too few senders fit, which would else fail with no name.
        let short = judging.short(&self.group, &examined);
        let asks = |l: usize| {
            let disputed = judging.disputes(&examined, l + 1);
            let due = |i: &u8| disputed.contains(i) || sent[l] && short.contains(i);
            dealers.iter().copied().filter(due).collect::<Vec<_>>()
        };
        let asked: Vec<_> = (0..n).map(asks).collect();
        let some: Vec<usize> = (0..n).filter(|l| !asked[*l].is_empty()).collect();
        some.iter().for_each(|l| self.send([*l], SHOW, 0, asked[*l].clone()));
        let each = self.shape.showing_len(&self.group);
        let bytes = asked.iter().map(Vec::len).sum::<usize>() * each;
        let end = self.context.current() + self.wait * 2 + self.passage(bytes).await?;
        self.until(Some(end), |side| some.iter().all(|l| side.has(REPLY + SHOW, *l, 0))).await?;
        let shown = self.take_all(REPLY + SHOW);
        let (seed, barred) = (self.seed(), self.barred.clone());
        let planned = self
            .work(move |g, _| {
                some.iter().for_each(|l| judging.settle(g, &mut examined, l + 1, &asked[*l], &shown[*l]));
                for (j, dealer) in dealers.iter().enumerate().filter(|(_, i)| short.contains(i)) {
                    let part = |l: usize| {
                        let at = asked[l].iter().position(|i| i == dealer)?;
                        Some(shown[l].get(each * at..each * (at + 1))?.to_vec())
                    };
                    let parts = Zeroizing::new(Vec::from_iter((0..n).map(|l| part(l).unwrap_or_default())));
                    judging.expose(g, j, &parts);
                }
                barred.lock().extend(judging.named(&examined));
                judging.plan(g, examined, &seed)
            })
            .await?;
        let (planned, request) = passed(planned)?;
        let echoes = self.ask(PLAN, request, prompt).await?;
        let shares = self.ask_each(OPEN, relay(&self.group, &echoes), prompt).await?;
        let (seed, barred) = (self.seed(), self.barred.clone());
        let made = self.work(move |g, strategy| {
            let tabling = planned.open(g, &shares, &seed).map_err(|(fault, named)| {
                barred.lock().extend(named);
                fault
            })?;
            barred.lock().extend(tabling.named());
            tabling.close(g, &strategy.map_collect_vec(0..tabling.nonces(g), |v| tabling.entry(g, v, 16)))
        });
        let made = made.await?;
        if let Err(Fault::BadLot(dealer)) = made {
            self.barred.lock().insert(dealer);
        }
        let (table, request) = passed(made)?;
        let vouches = self.ask(TABLE, request, prompt).await?;
        let card = passed(self.work(move |g, _| card(g, &table, &vouches, g.setting.t)).await?)?;
        self.send(0..n, CARD, 0, card);
        Some(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_seal_that_fails_sets_the_mark_and_none_follows() {
        let mark = AtomicBool::new(false);
        assert_eq!(sealed(&mark, || Ok(1)), Ok(1));
        assert_eq!(sealed(&mark, || Err::<u8, _>(Abort::Session)), Err(Abort::Session));
        assert!(!mark.load(SeqCst));
        assert_eq!(sealed(&mark, || Err::<u8, _>(Abort::Signature)), Err(Abort::Signature));
        assert!(mark.load(SeqCst));
        assert_eq!(sealed(&mark, || -> Result<u8, _> { panic!("a seal") }), Err(Abort::Signature));
        mark.store(false, SeqCst);
        let panics = || sealed(&mark, || -> Result<u8, _> { panic!("a seal") });
        assert!(std::panic::catch_unwind(panics).is_err() && mark.load(SeqCst));
    }
}
