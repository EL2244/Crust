//! The coordinator: it holds no secret of the key, keeps the stock full and serves clients.

use super::lock;
use super::remote::{Answer, Remote};
use super::stock::Stock;
use super::wire::{self, Call};
use crate::Result;
use crate::home::{hex, read, read_array, unhex};
use crate::options::Options;
use crate::reuse::{self, RULES, Rule, allotted};
use faest::{EM_128F, Params, PublicKey, Scheme, Variant};
use std::collections::HashSet;
use std::fs::{self, File};
use std::io::{BufRead, BufReader, Read, Write};
use std::net::SocketAddr;
use std::os::unix::net::{UnixListener, UnixStream};
use std::path::Path;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use std::sync::{Arc, Mutex, mpsc};
use std::thread::{Builder, ScopedJoinHandle, sleep};
use std::time::{Duration, Instant};
use tf_core::prg::{Prg, os_random};
use tf_tcp::{Peer, Switchboard, check_keys};
use tf_threshold::potluck::{Order, Presignature, Share};
use tf_threshold::{MAX_BATCH, MAX_PARTIES, PartyId, PartySet, Request, Sid};

/// How long the parties of a failed attempt are avoided.
const SUSPICION: Duration = Duration::from_secs(60);

/// How often parties are told to erase secrets whose presignatures the coordinator no longer has.
const SWEEP: Duration = Duration::from_secs(60);

/// How long a background task rests when it has nothing to do.
const REST: Duration = Duration::from_millis(10);

struct Coordinator {
    key: PublicKey,
    parties: Vec<Arc<Remote>>,
    /// The parties that make presignatures.
    committee: PartySet,
    /// Those of them that can sign.
    pool: PartySet,
    threshold: usize,
    rule: Rule,
    stock: Stock,
    /// The stock is refilled whenever it is smaller than this.
    target: usize,
    batch: usize,
    /// How long to wait for a party in an online round.
    timeout: Duration,
    /// The number of presignatures in the making.
    expected: Mutex<usize>,
    /// For each party, the presignatures that it can erase.
    spent: Vec<Mutex<Vec<Sid>>>,
    /// Recent failures, each with the parties that may be to blame.
    failures: Mutex<Vec<(Instant, PartySet)>>,
    /// When each signing or refill that is still running began.
    running: Mutex<Vec<Instant>>,
    made: AtomicUsize,
    taken: AtomicUsize,
    attempts: AtomicUsize,
}

/// Runs the coordinator until the process is stopped.
pub fn coordinate(mut options: Options) -> Result<()> {
    let directory = options.path("home")?;
    options.finish()?;
    let mut config = Options::from_text(&String::from_utf8(read(&directory.join("config"))?)?)?;
    let claim = File::open(&directory)?;
    claim.try_lock().map_err(|_| "a coordinator is already running in this directory")?;
    let refills = config.optional("refills")?.unwrap_or(1);
    let coordinator = &Coordinator::open(&directory, config)?;

    let socket = directory.join("socket");
    if socket.try_exists()? {
        fs::remove_file(&socket)?;
    }
    let clients = UnixListener::bind(socket)?;
    std::thread::scope(|scope| {
        for party in PartySet::all(coordinator.parties.len()).iter() {
            scope.spawn(move || coordinator.keep_in_touch(party));
            scope.spawn(move || coordinator.keep_clean(party));
        }
        for _ in 0..refills {
            scope.spawn(|| coordinator.keep_stocked());
        }
        let mut threads = Vec::<ScopedJoinHandle<_>>::new();
        for client in clients.incoming() {
            threads.extract_if(.., |thread| thread.is_finished()).for_each(|thread| drop(thread.join()));
            match client.and_then(|client| Builder::new().spawn_scoped(scope, || coordinator.serve(client))) {
                Ok(thread) => threads.push(thread),
                Err(_) => sleep(REST),
            }
        }
    });
    Ok(())
}

impl Coordinator {
    fn open(directory: &Path, mut config: Options) -> Result<Self> {
        let params = config.choice("params", Params::ALL.map(|params| (params.name(), params)))?;
        let scheme = Scheme { params: *params.unwrap_or(&EM_128F), variant: Variant::Prime };
        let addresses: Vec<SocketAddr> = config.list("addresses")?;
        let (threshold, batch): (usize, _) =
            (config.required("threshold")?, config.optional("batch")?.unwrap_or(1));
        if addresses.len() > MAX_PARTIES
            || !(2..=addresses.len()).contains(&threshold)
            || !(1..=MAX_BATCH).contains(&batch)
        {
            return Err("the number of parties, the threshold or the batch size is out of range".into());
        }
        let network = config.optional("network")?.unwrap_or_default();
        let board = Switchboard::new(network);
        let peer = |(party, &address)| {
            Ok(Peer { address, key: read_array(&directory.join(format!("channel-{party}.key")))? })
        };
        let peers = addresses.iter().enumerate().map(peer).collect::<Result<Vec<_>>>()?;
        check_keys(peers.iter())?;
        let remote = |(party, peer)| {
            Remote::new(party, Arc::clone(&board), wire::channel(party, [Some(peer), None], network))
        };

        let mut subset = |name, of: PartySet| -> Result<_> {
            let members = if config.has(name) { config.list(name)? } else { of.iter().collect() };
            let set = PartySet::new(of.iter().filter(|party| members.contains(party)));
            let valid = set.len() == members.len() && set.len() >= threshold;
            valid.then_some(set).ok_or_else(|| format!("invalid {name}").into())
        };
        let committee = subset("committee", PartySet::all(addresses.len()))?;
        if committee.len().div_ceil(2) < threshold {
            return Err("a committee of fewer than 2T - 1 has no honest majority".into());
        }
        let pool = subset("signers", committee)?;
        let rule = config.choice("reuse-rule", RULES)?.ok_or(reuse::MISSING)?;
        let settings = format!(
            "params {}, threshold {threshold}, signers {:?}, reuse-rule {rule:?}\n",
            scheme.params.name(),
            Vec::from_iter(pool.iter())
        );
        let coordinator = Self {
            key: PublicKey::from_bytes(scheme, &read_array(&directory.join("public.key"))?),
            parties: (0..).zip(peers).map(remote).collect(),
            committee,
            pool,
            threshold,
            rule,
            stock: Stock::open(directory.join("stock"), &settings)?,
            target: config.required("stock")?,
            batch,
            timeout: Duration::from_millis(config.optional::<u32>("timeout-ms")?.unwrap_or(2000).into()),
            expected: Mutex::new(0),
            spent: addresses.iter().map(|_| Mutex::default()).collect(),
            failures: Mutex::default(),
            running: Mutex::default(),
            made: AtomicUsize::new(0),
            taken: AtomicUsize::new(0),
            attempts: AtomicUsize::new(0),
        };
        config.finish().map(|()| coordinator)
    }

    /// Answers one client's lines.
    fn serve(&self, client: UnixStream) -> std::io::Result<()> {
        let (mut reader, mut line) = (BufReader::new(&client), String::new());
        while reader.by_ref().take(2 * wire::MAX_MESSAGE as u64 + 6).read_line(&mut line)? > 0 {
            let Some(request) = line.strip_suffix('\n') else { break };
            let answer = match (request, request.strip_prefix("sign ").and_then(unhex)) {
                (_, Some(message)) => {
                    self.while_running(|| self.sign(&message)).map(|signature| hex(&signature))
                }
                ("status", _) => Ok(self.status()),
                _ => Err("expected 'sign HEX' or 'status'".into()),
            };
            let answer =
                answer.map_or_else(|error| format!("error {error}\n"), |text| format!("ok {text}\n"));
            (&client).write_all(answer.as_bytes())?;
            line.clear();
        }
        Ok(())
    }

    fn status(&self) -> String {
        let up: Vec<_> =
            PartySet::all(self.parties.len()).iter().filter(|&party| self.is_up(party)).collect();
        let stock = self.stock.count();
        let [made, taken, attempts] =
            [&self.made, &self.taken, &self.attempts].map(|count| count.load(Relaxed));
        format!(r#"{{"up":{up:?},"stock":{stock},"made":{made},"taken":{taken},"attempts":{attempts}}}"#)
    }

    fn is_up(&self, party: PartyId) -> bool {
        self.parties[usize::from(party)].heard_within(self.timeout)
    }

    /// Tries quorums until one signs, all with one presignature unless the rule forbids that.
    fn sign(&self, message: &[u8]) -> Result<Vec<u8>> {
        let (mut taken, mut tried, mut unwilling, mut signature) = (Vec::new(), Vec::new(), Vec::new(), None);
        while signature.is_none()
            && tried.len() < 2 * self.pool.len()
            && let Some(quorum) = self.choose(&mut taken, &tried, &unwilling)?
            && let Some(presignature) = taken.last()
        {
            tried.push(quorum);
            signature = self.attempt(presignature, quorum, message, &mut unwilling);
        }
        self.taken.fetch_add(taken.len(), Relaxed);
        for party in self.pool.iter() {
            lock(&self.spent[usize::from(party)]).extend(taken.iter().map(Presignature::sid));
        }
        let reason =
            if taken.is_empty() { "no quorum that is up has a presignature" } else { "no quorum signed" };
        signature.ok_or(reason.into())
    }

    /// A quorum that has not been tried and is little suspect. If it needs a new presignature, this adds one
    /// to `taken`.
    fn choose(
        &self,
        taken: &mut Vec<Presignature>,
        tried: &[PartySet],
        unwilling: &[PartyId],
    ) -> Result<Option<PartySet>> {
        lock(&self.failures).retain(|(time, suspects)| time.elapsed() < SUSPICION && !suspects.is_empty());
        let failures = lock(&self.failures).clone();
        let suspicion = |party| failures.iter().filter(|(_, suspects)| suspects.contains(party)).count();
        let willing =
            PartySet::new(self.pool.iter().filter(|party| self.is_up(*party) && !unwilling.contains(party)));
        let size = self.rule.quorum_size(self.pool, self.threshold);
        let usable =
            |quorum: &PartySet| quorum.len() == size && quorum.is_subset(willing) && !tried.contains(quorum);

        if self.rule == Rule::Allot {
            let quorum = |sid: &Sid| Some(allotted(sid, self.pool, size)).filter(usable);
            let cost = |sid: &Sid| quorum(sid).map(|quorum| quorum.iter().map(suspicion).sum());
            let presignature = self.stock.take(&self.key, false, cost)?;
            let quorum = presignature.as_ref().and_then(|presignature| quorum(&presignature.sid()));
            taken.extend(presignature);
            return Ok(quorum);
        }
        let (mut members, mut prg): (Vec<_>, _) = (willing.iter().collect(), Prg::from_os());
        // Ties are broken at random, and if that gives only quorums that were tried, suspicion counts less.
        let draw = |noise: usize| {
            members.sort_by_cached_key(|&party| {
                256 * suspicion(party) + noise * usize::from(prg.bytes::<1>()[0])
            });
            PartySet::new(members.iter().copied().take(size))
        };
        let quorum = (1..=32).map(draw).find(usable);
        if quorum.is_some() && taken.is_empty() {
            taken.extend(self.stock.take(&self.key, self.rule == Rule::External, |_| Some(0))?);
        }
        Ok(quorum)
    }

    /// Runs both rounds with `quorum`, and notes who may be to blame if that fails.
    fn attempt(
        &self,
        presignature: &Presignature,
        quorum: PartySet,
        message: &[u8],
        unwilling: &mut Vec<PartyId>,
    ) -> Option<Vec<u8>> {
        self.attempts.fetch_add(1, Relaxed);
        let (sid, mut suspects) = (presignature.sid(), quorum);
        // A party that declines round 1 has refused the message. In round 2 its ticket may just be wrong.
        let mut round = |calls: Vec<(PartyId, Call)>, may_decline: bool| {
            let (mut shares, mut absent) = (Vec::new(), Vec::new());
            for (party, answer) in self.ask(&calls, self.timeout) {
                match answer {
                    Answer::Given(bytes) => shares.extend(Share::from_bytes(party, &bytes)),
                    Answer::Declined if may_decline => {}
                    _ => absent.push(party),
                }
            }
            if !absent.is_empty() {
                suspects = PartySet::new(absent.iter().copied());
                unwilling.extend(absent);
            }
            (shares.len() == quorum.len()).then_some(shares)
        };
        let mut both_rounds = || {
            let first = round(
                quorum.iter().map(|party| (party, Call::Round1(Order { sid, quorum, message }))).collect(),
                false,
            )?;
            let tickets = presignature.tickets(&self.key, message, &first).ok()?;
            let calls =
                presignature.signers().iter().zip(&tickets).filter(|(party, _)| quorum.contains(*party));
            let second = round(
                calls.map(|(party, &ticket)| (party, Call::Round2 { sid, ticket, message })).collect(),
                true,
            )?;
            presignature.combine(&self.key, message, &tickets[0], &second).ok()
        };
        let signature = both_rounds();

        let mut failures = lock(&self.failures);
        if signature.is_none() {
            failures.push((Instant::now(), suspects));
        } else {
            for (_, suspects) in failures.iter_mut() {
                *suspects = PartySet::new(suspects.iter().filter(|&party| !quorum.contains(party)));
            }
        }
        signature
    }

    /// Makes the calls in parallel. A party that has not answered within `patience` is unreachable.
    fn ask(&self, calls: &[(PartyId, Call)], patience: Duration) -> Vec<(PartyId, Answer)> {
        let ((sender, receiver), deadline) = (mpsc::channel(), Instant::now() + patience);
        calls.iter().for_each(|(party, call)| self.parties[usize::from(*party)].call(call, &sender));
        let next = || receiver.recv_timeout(deadline.saturating_duration_since(Instant::now())).ok();
        let mut answers: Vec<_> = std::iter::from_fn(next).take(calls.len()).collect();
        for &(party, _) in calls {
            if answers.iter().all(|(answered, _)| *answered != party) {
                answers.push((party, Answer::Unreachable));
            }
        }
        answers
    }

    /// Refills the stock whenever it is short. Several of these can run at once.
    fn keep_stocked(&self) -> ! {
        loop {
            let mut expected = lock(&self.expected);
            if self.stock.count() + *expected >= self.target
                || !self.committee.iter().all(|party| self.is_up(party))
            {
                drop(expected);
                sleep(REST);
                continue;
            }
            *expected += self.batch;
            drop(expected);
            if let Err(error) = self.while_running(|| self.refill(self.batch)) {
                eprintln!("coordinator: a refill failed: {error}");
                sleep(self.timeout);
            }
            *lock(&self.expected) -= self.batch;
        }
    }

    fn refill(&self, count: usize) -> Result<()> {
        let request = Request::new(self.committee, self.pool, count);
        let call = Call::Presign { name: os_random(), request };
        let calls: Vec<_> = self.committee.iter().map(|party| (party, call.clone())).collect();
        // Some member is honest, so copies that all agree are right.
        let mut agreed = None;
        for (party, answer) in self.ask(&calls, wire::TIMEOUT) {
            let Answer::Given(copy) = answer else {
                return Err(format!("party {party} did not finish").into());
            };
            if agreed.replace(copy).is_some_and(|earlier| Some(earlier) != agreed) {
                return Err("the parties sent different presignatures".into());
            }
        }
        let batch = agreed.unwrap_or_default();
        for encoding in batch.chunks((batch.len() / count).max(1)) {
            self.stock.add(Presignature::from_bytes(&self.key, encoding)?.sid(), encoding)?;
        }
        self.made.fetch_add(count, Relaxed);
        Ok(())
    }

    /// Tells a party what it can erase, which also shows whether it is up.
    fn keep_in_touch(&self, party: PartyId) -> ! {
        loop {
            let mut sids = std::mem::take(&mut *lock(&self.spent[usize::from(party)]));
            // Whatever is left out here, or does not arrive, is found by `keep_clean`.
            sids.truncate(wire::MAX_MESSAGE / size_of::<Sid>());
            self.ask(&[(party, Call::Discard(&sids))], self.timeout);
            sleep(self.timeout / 4);
        }
    }

    /// Finds the secrets that a party still holds after a crash or a failed refill.
    fn keep_clean(&self, party: PartyId) -> ! {
        loop {
            let Some((_, Answer::Given(held))) = self.ask(&[(party, Call::List)], SWEEP).pop() else {
                sleep(self.timeout);
                continue;
            };
            // A listed presignature may be on its way into the stock, or be taken out before we look.
            self.outlast_running();
            let stocked: HashSet<_> = self.stock.sids().into_iter().collect();
            self.outlast_running();
            let lost = held.as_chunks().0.iter().filter(|&sid| !stocked.contains(sid));
            lock(&self.spent[usize::from(party)]).extend(lost);
            sleep(SWEEP);
        }
    }

    fn while_running<T>(&self, work: impl FnOnce() -> T) -> T {
        let began = Instant::now();
        lock(&self.running).push(began);
        let result = work();
        let mut running = lock(&self.running);
        let position = running.iter().position(|&other| other == began).expect("added above");
        running.swap_remove(position);
        result
    }

    /// Waits for every signing and refill that has already begun.
    fn outlast_running(&self) {
        let now = Instant::now();
        while lock(&self.running).iter().any(|&began| began <= now) {
            sleep(REST);
        }
    }
}

#[cfg(test)]
mod tests;
