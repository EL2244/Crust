//! All parties and the coordinator in one process, over the meter. Demo, tests and benchmark share these runs.
#![allow(dead_code, clippy::result_large_err, clippy::too_many_arguments)]
use harness::meter::{Replies, Silence};
use harness::seed::Seeds;
use harness::{Meter, Phase, To, stock};
use moulin_core::field::Fp;
use moulin_helped::committee::{self, pick_signers};
use moulin_helped::coordinator::{Fallback, FourRounds, long, long_key_file};
use moulin_helped::deposit::{Long, Ready, SHORT};
use moulin_helped::sealed::{Desk, KeyGen, Keying, Prepare, Reshare};
use moulin_helped::short::Short;
use moulin_helped::{keygen, reshare};
use moulin_majority::committee::{Committee, Share, Shared, Task};
use moulin_majority::coordinator::{Failure, Online, Turn};
use moulin_majority::sealed::{Source, Stop};
use moulin_majority::select::{Findings, Selector};
use moulin_majority::wire::Reply;
use moulin_majority::{Abort, Step, ext, require};

/// One machine: its ML-KEM seed, its share, and the sessions that it runs. It never overwrites a share.
#[derive(Default)]
pub struct Node {
    pub kem: Vec<u8>,
    pub hedge: Vec<u8>,
    pub share: Option<Share>,
    pub keygen: Option<KeyGen>,
    pub reshare: Option<Reshare>,
    pub prepare: Option<Prepare>,
    pub ready: Option<Ready>,
    pub long: Option<Long>,
    pub short: Option<Short>,
    /// Whether the own test of the last short phase passed.
    pub passed: Option<bool>,
    /// The error on which the machine left its last session, if any.
    pub aborted: Option<Abort>,
    waits: bool,
}

/// The machines, and a counter for seeds. The party with index i of a committee is machine first + i - 1.
pub struct World {
    pub nodes: Vec<Node>,
    pub seeds: Seeds,
    /// Whether sessions run under the sealed layer.
    pub sealed: bool,
    /// Whether the meter counts one key, so that a refused key counts in the cost of the next.
    pub one_key: bool,
    pub count: u64,
    complains: bool,
    /// The coordinator's share of the last round of each short phase that reached it.
    pub coordinator_share: Vec<Vec<Fp>>,
}

/// The message M' of FIPS 204 for a context and a message.
pub fn framed(context: &[u8], message: &[u8]) -> Vec<u8> {
    [&[0, context.len() as u8], context, message].concat()
}

/// What the coordinator hears: a message, silence, or in a batch and an online phase the byte of a complaint.
fn heard(replies: Replies<Abort>, complains: bool) -> Vec<Option<Vec<u8>>> {
    let one = |reply| match reply {
        Ok(message) => Some(message),
        Err(Silence::Aborted(Abort::Complaint(j))) if complains => Some(vec![j]),
        Err(_) => None,
    };
    replies.into_iter().map(one).collect()
}

fn note<T>(waits: &mut bool, step: Step<T>, keep: impl FnOnce(T)) -> Vec<u8> {
    match step {
        Step::Send(message) => message,
        Step::Done(result, message) => {
            *waits = false;
            keep(result);
            message
        }
    }
}

impl World {
    pub fn new(machines: usize, seeds: Seeds) -> World {
        let lasting = |purpose, i| seeds.get::<64>(purpose, i, 0).to_vec();
        let node = |i| Node { kem: lasting("kem", i), hedge: lasting("hedge", i), ..Node::default() };
        World {
            nodes: (0..machines).map(node).collect(),
            seeds,
            sealed: true,
            one_key: false,
            count: 0,
            complains: false,
            coordinator_share: Vec::new(),
        }
    }

    /// The same with the layer off.
    pub fn unsealed(machines: usize, seeds: Seeds) -> World {
        World { sealed: false, ..World::new(machines, seeds) }
    }

    /// The committee of n machines from first on.
    pub fn committee(&self, t: usize, f: usize, first: usize, n: usize) -> Committee {
        let keys: Vec<_> = self.nodes[first..first + n]
            .iter()
            .map(|x| ext::kem_key(x.kem[..].try_into().unwrap()))
            .collect();
        committee::new(t as u8, f as u8, &keys, &[first as u8; 96]).unwrap()
    }

    /// Begins a session, and gives its number.
    fn begin(&mut self, meter: &mut Meter, phase: Phase) -> u64 {
        if !(self.one_key && phase == Phase::Keygen && meter.of(phase).begun > 0) {
            meter.begin(phase);
        }
        self.complains = phase == Phase::Offline || phase == Phase::Online;
        self.nodes.iter_mut().for_each(|node| node.aborted = None);
        self.count += 1;
        self.count
    }

    /// Hands a reply to the machines that still wait. places gives the machine at each place.
    fn answer(
        &mut self,
        meter: &mut Meter,
        places: &[usize],
        reply: &Reply,
        counts: bool,
        step: impl Fn(&mut Node, &[u8]) -> Result<Vec<u8>, Abort> + Sync,
    ) -> Vec<Option<Vec<u8>>> {
        let waiting: Vec<usize> = (0..places.len()).filter(|&p| self.nodes[places[p]].waits).collect();
        let (ids, each): (Vec<_>, Vec<_>) =
            meter.coordinator(|| waiting.iter().map(|&p| (places[p], reply.to(p))).unzip());
        let step = |_, node: &mut Node, bytes: &[u8]| {
            step(node, bytes).inspect_err(|&abort| (node.waits, node.aborted) = (false, Some(abort)))
        };
        let got = if counts {
            meter.round(&ids, &mut self.nodes, To::Each(&each), step)
        } else {
            meter.deliver(&ids, &mut self.nodes, To::Each(&each), step)
        };
        let mut messages = vec![None; places.len()];
        waiting.iter().zip(heard(got, self.complains)).for_each(|(&p, message)| messages[p] = message);
        messages
    }

    /// The rounds of key generation or resharing after the first. Each new party must confirm.
    fn keying(
        &mut self,
        meter: &mut Meter,
        places: &[usize],
        mut desk: Keying,
        mut messages: Vec<Option<Vec<u8>>>,
    ) -> Result<Shared, Failure> {
        loop {
            match meter.coordinator(|| desk.round(&messages)).map_err(Failure::Abort)? {
                Turn::Reply(reply) => {
                    messages = self.answer(meter, places, &reply, true, |node, bytes| {
                        let (share, mut waits) = (&mut node.share, true);
                        let message = match (&mut node.keygen, &mut node.reshare) {
                            (Some(party), _) => {
                                note(&mut waits, party.round(bytes)?, |made| *share = Some(made))
                            }
                            (_, Some(party)) => note(&mut node.waits, party.round(bytes)?, |made| {
                                *share = made.or(share.take())
                            }),
                            _ => return Err(Abort::OutOfTurn),
                        };
                        Ok(message)
                    })
                }
                Turn::Done(shared, reply) => {
                    let holds =
                        |node: &Node| node.share.as_ref().is_some_and(|s| s.public.name == shared.name);
                    places.iter().for_each(|&i| self.nodes[i].waits = holds(&self.nodes[i]));
                    let confirmed = self.answer(meter, places, &reply, false, |node, bytes| {
                        match (node.keygen.take(), node.reshare.take()) {
                            (Some(party), _) => party.confirm(bytes).map(|_| vec![]),
                            (_, Some(party)) => party.confirm(bytes).map(|_| vec![]),
                            _ => Err(Abort::OutOfTurn),
                        }
                    });
                    let all =
                        confirmed.iter().flatten().filter(|m| m.is_empty()).count() == shared.committee.n();
                    return if all { Ok(shared) } else { Err(Failure::Abort(Abort::Inconsistent)) };
                }
            }
        }
    }

    /// One run of key generation on the machines from first on.
    pub fn keygen_once(
        &mut self,
        meter: &mut Meter,
        committee: &Committee,
        first: usize,
    ) -> Result<Shared, Failure> {
        let (places, count, seeds): (Vec<usize>, _, _) =
            ((first..first + committee.n()).collect(), self.begin(meter, Phase::Keygen), self.seeds);
        let sealed = self.sealed;
        let (desk, task) =
            meter.coordinator(|| Keying::keygen(committee, sealed)).ok_or(Failure::Abort(Abort::Task))?;
        let got = meter.round(&places, &mut self.nodes, To::All(&task), |i, node, task| {
            require(node.share.is_none(), Abort::Task)?;
            let [a, b, c] = [0, 1, 2].map(|k| seeds.get("keygen", i, 3 * count + k));
            let (kem, hedge) = (node.kem[..].try_into().unwrap(), node.hedge[..].try_into().unwrap());
            let (party, message) = if sealed {
                KeyGen::start(committee, kem, task, &Source::new(&a, hedge, 0))?
            } else {
                let (party, message) = keygen::KeyGen::start(committee, kem, task, &[a, b])?;
                (KeyGen::unsealed(party, &c), message)
            };
            (node.keygen, node.reshare, node.waits) = (Some(party), None, true);
            Ok(message)
        });
        self.keying(meter, &places, desk, heard(got, false))
    }

    /// Key generation, again after a key that fails its test of size. A cheater can force such an end, so eight runs
    /// are the most.
    pub fn keygen(
        &mut self,
        meter: &mut Meter,
        committee: &Committee,
        first: usize,
    ) -> Result<Shared, Failure> {
        for _ in 1..8 {
            match self.keygen_once(meter, committee, first) {
                Err(Failure::Abort(Abort::Retry)) => {}
                done => return done,
            }
        }
        self.keygen_once(meter, committee, first)
    }

    /// Resharing from the set of the old committee, whose machines start at old, to the machines from new on.
    pub fn reshare(
        &mut self,
        meter: &mut Meter,
        from: &Shared,
        old: usize,
        set: &[u8],
        to: &Committee,
        new: usize,
    ) -> Result<Shared, Failure> {
        let places: Vec<usize> = set.iter().map(|&i| old + i as usize - 1).chain(new..new + to.n()).collect();
        let (count, seeds, sealed) = (self.begin(meter, Phase::Reshare), self.seeds, self.sealed);
        let (desk, task) = meter
            .coordinator(|| Keying::reshare(from, set, to, sealed))
            .ok_or(Failure::Abort(Abort::Task))?;
        let got = meter.round(&places, &mut self.nodes, To::All(&task), |i, node, task| {
            let (own, kem) =
                ([0, 1].map(|k| seeds.get("reshare", i, 2 * count + k)), node.kem[..].try_into().unwrap());
            let (old, hedge) = (i < new || i >= new + to.n(), node.hedge[..].try_into().unwrap());
            let off = |(party, message)| (Reshare::unsealed(party), message);
            let (party, message) = match &node.share {
                Some(share) if old && sealed => {
                    Reshare::give(share, to, kem, task, &Source::new(&own[0], hedge, 0))?
                }
                Some(share) if old => off(reshare::Reshare::give(share, to, kem, task, &own)?),
                Some(_) => return Err(Abort::Task),
                None if sealed => Reshare::take(from, to, kem, task, &Source::new(&own[0], hedge, 0))?,
                None => off(reshare::Reshare::take(from, to, kem, task, &own)?),
            };
            (node.keygen, node.reshare, node.waits) = (None, Some(party), true);
            Ok(message)
        });
        self.keying(meter, &places, desk, heard(got, false))
    }

    /// One batch with its deposit. It gives the coordinator's batch, or the findings of a failure.
    pub fn prepare(
        &mut self,
        meter: &mut Meter,
        on: &Shared,
        first: usize,
        task: &Task,
    ) -> Result<Ready, Findings> {
        let (count, seeds, sealed) = (self.begin(meter, Phase::Offline), self.seeds, self.sealed);
        let machines = |set: &[u8]| set.iter().map(|&i| first + i as usize - 1).collect::<Vec<_>>();
        let strings = [0, 1].map(|k| seeds.get("strings", 0, 2 * count + k));
        let (mut desk, bytes) =
            meter.coordinator(|| Desk::start(on, task, strings, sealed)).ok_or_else(Findings::default)?;
        let got =
            meter.round(&machines(&task.group.old), &mut self.nodes, To::All(&bytes), |i, node, task| {
                let share = node.share.as_ref().ok_or(Abort::Task)?;
                let seed = seeds.get("prepare", i, count);
                let (party, message) = if sealed {
                    Prepare::start(share, task, &Source::new(&seed, node.hedge[..].try_into().unwrap(), 0))?
                } else {
                    Prepare::unsealed(share, task, &seed)?
                };
                (node.prepare, node.ready, node.waits) = (Some(party), None, true);
                Ok(message)
            });
        let mut messages = heard(got, true);
        let step = |node: &mut Node, bytes: &[u8]| {
            let (step, ready) =
                (node.prepare.as_mut().ok_or(Abort::OutOfTurn)?.round(bytes)?, &mut node.ready);
            Ok(note(&mut node.waits, step, |made| *ready = made))
        };
        loop {
            let places = machines(&desk.group().old);
            match meter.coordinator(|| desk.round(&messages)) {
                Ok(Turn::Reply(reply)) => {
                    messages = self.answer(meter, &places, &reply, true, step);
                    let now = machines(&desk.group().old);
                    messages = now
                        .iter()
                        .map(|i| messages[places.iter().position(|p| p == i).unwrap()].take())
                        .collect();
                }
                Ok(Turn::Done(batch, reply)) => {
                    let terms = self.answer(meter, &places, &reply, true, step);
                    return meter.coordinator(|| desk.collect(batch, &terms)).map_err(findings);
                }
                Err(Stop::Hand(hand)) => {
                    let shut: Vec<usize> = (0..hand.len()).filter(|&p| !hand[p].is_empty()).collect();
                    let (ids, each): (Vec<_>, Vec<_>) =
                        shut.iter().map(|&p| (places[p], hand[p].clone())).unzip();
                    let got =
                        meter.round(&ids, &mut self.nodes, To::Each(&each), |_, node, tags| {
                            match node.prepare.take().ok_or(Abort::OutOfTurn)?.handed(tags) {
                                Abort::Complaint(j) => Ok(vec![j]),
                                other => Err(other),
                            }
                        });
                    let mut answers = vec![None; hand.len()];
                    shut.iter().zip(heard(got, false)).for_each(|(&p, answer)| answers[p] = answer);
                    return Err(desk.handed(&answers));
                }
                Err(Stop::Failed(Failure::Disclose)) => {
                    let got = meter.round(&places, &mut self.nodes, To::All(&[]), |_, node, _| {
                        node.prepare.take().and_then(Prepare::disclose).ok_or(Abort::OutOfTurn)
                    });
                    return Err(meter.coordinator(|| desk.identify(&heard(got, false))));
                }
                Err(Stop::Failed(failure)) => return Err(findings(failure)),
            }
        }
    }

    /// Sends a request to the machines at some places, and gives their answers by place.
    fn open(
        &mut self,
        meter: &mut Meter,
        places: &[usize],
        asked: &[usize],
        request: &[u8],
        start: impl Fn(&mut Node, &[u8]) -> Result<Vec<u8>, Abort> + Sync,
    ) -> Vec<Option<Vec<u8>>> {
        let ids: Vec<usize> = asked.iter().map(|&p| places[p]).collect();
        let got = meter.round(&ids, &mut self.nodes, To::All(request), |_, node, request| {
            start(node, request)
                .inspect(|_| node.waits = true)
                .inspect_err(|&abort| node.aborted = Some(abort))
        });
        let mut messages = vec![None; places.len()];
        asked.iter().zip(heard(got, true)).for_each(|(&p, message)| messages[p] = message);
        messages
    }

    /// One short phase among the signers. It gives the signatures, or the findings of a failure.
    pub fn sign_short(
        &mut self,
        meter: &mut Meter,
        ready: &mut Ready,
        first: usize,
        task: &Task,
        numbers: &[u8],
        message: &[u8],
    ) -> Result<Vec<Vec<u8>>, Findings> {
        self.begin(meter, Phase::Online);
        let places: Vec<usize> = ready.batch().ch.group.old.iter().map(|&i| first + i as usize - 1).collect();
        let (desk, request) =
            meter.coordinator(|| FourRounds::start(ready, &task.group.old, numbers, message)).unwrap();
        let messages = self.open(meter, &places, ready.signers(), &request, |node, request| {
            let (party, first) = node.ready.as_mut().ok_or(Abort::Task)?.sign_short(request, message)?;
            (node.short, node.passed) = (Some(party), None);
            Ok(first)
        });
        self.short_rounds(meter, ready, &places, numbers.len(), desk, messages)
    }

    /// One short phase on the key file of this sharing.
    pub fn sign_file_short(
        &mut self,
        meter: &mut Meter,
        ready: &mut Ready,
        first: usize,
        task: &Task,
        numbers: &[u8],
        on: &Shared,
        old: &[u8],
    ) -> Result<Vec<Vec<u8>>, Findings> {
        self.begin(meter, Phase::Online);
        let places: Vec<usize> = ready.batch().ch.group.old.iter().map(|&i| first + i as usize - 1).collect();
        let (desk, request) =
            meter.coordinator(|| FourRounds::key_file(ready, &task.group.old, numbers, on, old)).unwrap();
        let messages = self.open(meter, &places, ready.signers(), &request, |node, request| {
            let (own, share) = (node.ready.as_mut().ok_or(Abort::Task)?, node.share.as_ref());
            let (party, first) = own.sign_own_file(request, share.ok_or(Abort::Task)?, old)?;
            (node.short, node.passed) = (Some(party), None);
            Ok(first)
        });
        self.short_rounds(meter, ready, &places, numbers.len(), desk, messages)
    }

    /// The rounds of a short phase on this many attempts, from the first messages on.
    fn short_rounds(
        &mut self,
        meter: &mut Meter,
        ready: &Ready,
        places: &[usize],
        attempts: usize,
        mut desk: FourRounds,
        mut messages: Vec<Option<Vec<u8>>>,
    ) -> Result<Vec<Vec<u8>>, Findings> {
        let step = |node: &mut Node, bytes: &[u8]| {
            let step = node
                .short
                .as_mut()
                .ok_or(Abort::OutOfTurn)?
                .round(node.ready.as_mut().ok_or(Abort::Task)?, bytes)?;
            let passed = &mut node.passed;
            Ok(note(&mut node.waits, step, |own| *passed = Some(own)))
        };
        loop {
            match meter.coordinator(|| desk.round(ready, &messages)).map_err(findings)? {
                Turn::Reply(reply) => messages = self.answer(meter, places, &reply, true, step),
                Turn::Done(signatures, reply) => {
                    meter.attempts(attempts as u64, signatures.len() as u64);
                    if reply.private.is_empty() {
                        self.coordinator_share.push(desk.share().to_vec());
                    } else {
                        self.answer(meter, places, &reply, false, step);
                    }
                    return Ok(signatures);
                }
            }
        }
    }

    /// One long phase among all holders.
    pub fn sign_long(
        &mut self,
        meter: &mut Meter,
        ready: &mut Ready,
        first: usize,
        task: &Task,
        numbers: &[u8],
        message: &[u8],
    ) -> Result<Vec<Vec<u8>>, Findings> {
        self.begin(meter, Phase::Online);
        let places: Vec<usize> = ready.batch().ch.group.old.iter().map(|&i| first + i as usize - 1).collect();
        let (desk, request) = meter.coordinator(|| long(ready, &task.group.old, numbers, message)).unwrap();
        let messages =
            self.open(meter, &places, &ready.batch().ch.group.olds(), &request, |node, request| {
                let own = node.ready.as_mut().ok_or(Abort::Task)?;
                let start =
                    if own.batch().ch.among(own.signers()) { Ready::sign_long } else { Ready::help_long };
                let (party, first) = start(own, request, message)?;
                node.long = Some(party);
                Ok(first)
            });
        self.long_rounds(meter, ready, &places, numbers.len(), desk, messages)
    }

    /// One long phase on the key file of this sharing.
    pub fn sign_file_long(
        &mut self,
        meter: &mut Meter,
        ready: &mut Ready,
        first: usize,
        task: &Task,
        numbers: &[u8],
        on: &Shared,
        old: &[u8],
    ) -> Result<Vec<Vec<u8>>, Findings> {
        self.begin(meter, Phase::Online);
        let places: Vec<usize> = ready.batch().ch.group.old.iter().map(|&i| first + i as usize - 1).collect();
        let (desk, request) =
            meter.coordinator(|| long_key_file(ready, &task.group.old, numbers, on, old)).unwrap();
        let messages =
            self.open(meter, &places, &ready.batch().ch.group.olds(), &request, |node, request| {
                let (own, share) = (node.ready.as_mut().ok_or(Abort::Task)?, node.share.as_ref());
                let signs = own.batch().ch.among(own.signers());
                let start = if signs { Ready::sign_own_file_long } else { Ready::help_own_file_long };
                let (party, first) = start(own, request, share.ok_or(Abort::Task)?, old)?;
                node.long = Some(party);
                Ok(first)
            });
        self.long_rounds(meter, ready, &places, numbers.len(), desk, messages)
    }

    /// The rounds of a long phase on this many attempts, from the first messages on.
    fn long_rounds(
        &mut self,
        meter: &mut Meter,
        ready: &Ready,
        places: &[usize],
        attempts: usize,
        mut desk: Online,
        mut messages: Vec<Option<Vec<u8>>>,
    ) -> Result<Vec<Vec<u8>>, Findings> {
        let step = |node: &mut Node, bytes: &[u8]| {
            let ready = node.ready.as_mut().ok_or(Abort::Task)?;
            let step = node.long.as_mut().ok_or(Abort::OutOfTurn)?.round(ready, bytes)?;
            Ok(note(&mut node.waits, step, |_| ()))
        };
        loop {
            match meter.coordinator(|| desk.round(ready.batch(), &messages)).map_err(findings)? {
                Turn::Reply(reply) => messages = self.answer(meter, places, &reply, true, step),
                Turn::Done(signatures, reply) => {
                    meter.attempts(attempts as u64, signatures.len() as u64);
                    let late = if reply.private.is_empty() {
                        vec![]
                    } else {
                        self.answer(meter, places, &reply, false, step)
                    };
                    let found = ready.complaints(&late);
                    return if found.disputes.is_empty() { Ok(signatures) } else { Err(found) };
                }
            }
        }
    }

    /// Signs messages 0, 1, .. on whole batches, one attempt at a time. After this many short phases in a row with no
    /// signature it takes a long one, which identifies a cheater. It ends after this many batches have been spent, and
    /// gives the count of signatures and of failures.
    pub fn serve(
        &mut self,
        meter: &mut Meter,
        on: &Shared,
        first: usize,
        selector: &mut Selector,
        packs: bool,
        patience: usize,
        batches: usize,
    ) -> Option<(u64, usize)> {
        let everyone: Vec<u8> = (1..=on.committee.n() as u8).collect();
        let (mut signed, mut failures, mut spent, mut rule) = (0u64, 0, 0, Fallback::new(patience));
        while spent < batches {
            // Failures that leave no finding could go on without end.
            (failures < 1_000).then_some(())?;
            let pick = selector.pick(&everyone)?;
            let (set, k, w) = if packs { selector.widen(&pick) } else { (pick.parties.clone(), 0, 0) };
            let signers = pick_signers(selector, &pick.parties, on.committee.t());
            let task = committee::batch(on, &set, &signers, pick.attempts, k, w)?;
            let found = self.prepare(meter, on, first, &task).and_then(|mut ready| {
                meter.attempts((task.attempts - ready.batch().left().len()) as u64, 0);
                for number in ready.batch().left() {
                    let message = signed.to_le_bytes();
                    let name = on.key.mu(&message);
                    let short = rule.next(&name, 1, true).1 == SHORT;
                    let sign = if short { Self::sign_short } else { Self::sign_long };
                    if let Some(signature) =
                        sign(self, meter, &mut ready, first, &task, &[number], &framed(b"", &message))?
                            .first()
                    {
                        stock::assert_verifies(on.key.bytes(), b"", &message, signature);
                        meter.signed();
                        selector.signed();
                        rule.signed(&name);
                        signed += 1;
                    }
                }
                Ok(())
            });
            match found {
                Ok(()) => spent += 1,
                Err(found) => {
                    selector.note(&found);
                    failures += 1;
                }
            }
        }
        Some((signed, failures))
    }
}

fn findings(failure: Failure) -> Findings {
    match failure {
        Failure::Found(found) => found,
        _ => Findings::default(),
    }
}

/// The selector for a committee, whose batches take this many attempts.
pub fn selector(committee: &Committee, attempts: usize) -> Selector {
    Selector::with(committee.n(), committee.least(), committee.f(), attempts)
}
