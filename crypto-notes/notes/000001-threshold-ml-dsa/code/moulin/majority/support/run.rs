//! All parties and the coordinator in one process, over the meter. Demo, tests and benchmark share these runs.
#![allow(dead_code, clippy::result_large_err)]
use harness::meter::{Replies, Silence};
use harness::seed::Seeds;
use harness::{Meter, Phase, To, stock};
use moulin_majority::committee::{Committee, Share, Shared, Task};
use moulin_majority::coordinator::{Failure, Online, Turn, complaints};
use moulin_majority::sealed::{KeyGen, Keying, Prepare, Preparing, Reshare, Source, Stop, handed};
use moulin_majority::select::{Findings, Selector};
use moulin_majority::sign::{Batch, Signing};
use moulin_majority::wire::Reply;
use moulin_majority::{Abort, Step, ext, keygen, prepare, require, reshare};

/// One machine: its ML-KEM seed, its share, and the sessions that it runs. It never overwrites a share, and it drops
/// its sessions and its batch after a failed test.
#[derive(Default)]
pub struct Node {
    pub kem: Vec<u8>,
    pub hedge: Vec<u8>,
    pub share: Option<Share>,
    /// The key of a resharing that the machine has joined, which it serves also with no share.
    pub joined: Vec<u8>,
    pub keygen: Option<KeyGen>,
    pub reshare: Option<Reshare>,
    pub prepare: Option<Prepare>,
    pub batch: Option<Batch>,
    pub signing: Option<Signing>,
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
    /// The count of sessions serves as a clock. A batch expires after this many, and the coordinator retires it before.
    pub lifetime: u64,
    born: u64,
    complains: bool,
}

/// The message M' of FIPS 204 for a context and a message.
pub fn framed(context: &[u8], message: &[u8]) -> Vec<u8> {
    [&[0, context.len() as u8], context, message].concat()
}

/// The bytes of a ready batch at one holder, were it written out: the opened difference to the key's mask, and for each
/// attempt the points mod P and mod q and the public image.
pub fn batch_bytes(attempts: usize) -> usize {
    (44 * 2_816 + attempts * (44 * (2_816 + 256 + 121) + 23 * (2_816 + 1_536))) / 8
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
            lifetime: u64::MAX,

            born: 0,
            complains: false,
        }
    }

    /// The same with the layer off, which is the form of the Lean model.
    pub fn unsealed(machines: usize, seeds: Seeds) -> World {
        World { sealed: false, ..World::new(machines, seeds) }
    }

    /// The committee of n machines from first on.
    pub fn committee(&self, t: usize, first: usize, n: usize) -> Committee {
        let keys: Vec<_> = self.nodes[first..first + n]
            .iter()
            .map(|x| ext::kem_key(x.kem[..].try_into().unwrap()))
            .collect();
        Committee::new(t as u8, &keys, &[first as u8; 96]).unwrap()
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

    /// Hands a reply to the machines that still wait. places gives the machine at each place. The coordinator forms
    /// the bytes of each reader.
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
            step(node, bytes).inspect_err(|&abort| {
                (node.waits, node.aborted) = (false, Some(abort));
                (node.keygen, node.reshare, node.prepare, node.batch, node.signing) =
                    (None, None, None, None, None);
            })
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
        let (desk, task) = meter.coordinator(|| Keying::keygen(committee, sealed));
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
            node.joined = from.key.bytes().to_vec();
            Ok(message)
        });
        self.keying(meter, &places, desk, heard(got, false))
    }

    /// One batch. It gives the coordinator's batch, or the findings of a failure.
    pub fn prepare(
        &mut self,
        meter: &mut Meter,
        on: &Shared,
        first: usize,
        task: Task,
    ) -> Result<Batch, Findings> {
        let (count, seeds, set) = (self.begin(meter, Phase::Offline), self.seeds, task.group.old.clone());
        let sealed = self.sealed;
        self.born = count;
        let machines = |set: &[u8]| set.iter().map(|&i| first + i as usize - 1).collect::<Vec<_>>();
        let (mut desk, bytes): (Preparing, _) = meter.coordinator(|| {
            Preparing::start(on, task, [0, 1].map(|k| seeds.get("strings", 0, 2 * count + k)), sealed)
        });
        let got = meter.round(&machines(&set), &mut self.nodes, To::All(&bytes), |i, node, task| {
            let (share, seed) = (node.share.as_ref().ok_or(Abort::Task)?, seeds.get("prepare", i, count));
            let (party, message) = if sealed {
                Prepare::start(share, task, &Source::new(&seed, node.hedge[..].try_into().unwrap(), 0))?
            } else {
                let (party, message) = prepare::Prepare::start(share, task, &seed)?;
                (Prepare::unsealed(party), message)
            };
            (node.prepare, node.batch, node.waits) = (Some(party), None, true);
            Ok(message)
        });
        let mut messages = heard(got, true);
        let step = |node: &mut Node, bytes: &[u8]| {
            let (step, batch) =
                (node.prepare.as_mut().ok_or(Abort::OutOfTurn)?.round(bytes)?, &mut node.batch);
            Ok(note(&mut node.waits, step, |made| *batch = made))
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
                    let found =
                        complaints(desk.group(), &set, &self.answer(meter, &places, &reply, false, step));
                    return if found.disputes.is_empty() { Ok(batch) } else { Err(found) };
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
                    return Err(handed(desk.group(), &set, &hand, &answers));
                }
                Err(Stop::Failed(Failure::Disclose)) => {
                    let got = meter.round(&places, &mut self.nodes, To::All(&[]), |_, node, _| {
                        node.prepare.take().and_then(Prepare::disclose).ok_or(Abort::OutOfTurn)
                    });
                    return Err(meter.coordinator(|| desk.identify(&heard(got, false))));
                }
                Err(Stop::Failed(Failure::Found(found))) => return Err(found),
                Err(Stop::Failed(Failure::Abort(_))) => return Err(Findings::default()),
            }
        }
    }

    /// One online phase on these attempts. It gives the signatures, or the findings of a failure.
    pub fn sign(
        &mut self,
        meter: &mut Meter,
        batch: &mut Batch,
        first: usize,
        task: &Task,
        numbers: &[u8],
        message: &[u8],
    ) -> Result<Vec<Vec<u8>>, Findings> {
        let desk = |batch: &mut Batch| Online::start(batch, &task.group.old, numbers, message);
        let party =
            |node: &mut Node, request: &[u8]| node.batch.as_mut().ok_or(Abort::Task)?.sign(request, message);
        self.online(meter, batch, first, task, numbers, desk, party)
    }

    /// These machines retire their committee, on a valid key file of their key for a committee of higher order. The
    /// number of a committee's first machine, which fills its context, stands for its order here.
    pub fn retire(&mut self, machines: std::ops::Range<usize>, file: &[u8]) -> bool {
        let Some((later, _)) = moulin_majority::key_file::read(file) else { return false };
        let higher = later.committee.bytes().last().is_some_and(|&first| first as usize >= machines.end);
        let key = later.key.bytes();
        let holds = |node: &Node| node.share.as_ref().is_some_and(|share| share.public.key.bytes() == key);
        let due =
            self.nodes[machines].iter_mut().filter(|node| higher && (node.joined == key || holds(node)));
        due.map(|node| {
            (node.keygen, node.reshare, node.prepare, node.batch, node.signing) =
                (None, None, None, None, None);
            node.kem.fill(0);
            node.hedge.fill(0);
            (node.share, node.joined) = (None, Vec::new());
        })
        .count()
            > 0
    }

    /// An online phase on the key file of the sharing on, which came from the sharing named old.
    pub fn sign_key_file(
        &mut self,
        meter: &mut Meter,
        batch: &mut Batch,
        first: usize,
        task: &Task,
        (on, old): (&Shared, &[u8]),
    ) -> Result<Vec<Vec<u8>>, Findings> {
        let (numbers, report) = (batch.left(), moulin_majority::key_file::report(on, old));
        let desk =
            |batch: &mut Batch| moulin_majority::key_file::ask(batch, &task.group.old, &numbers, &report);
        let party = |node: &mut Node, request: &[u8]| {
            moulin_majority::key_file::sign(
                node.batch.as_mut().ok_or(Abort::Task)?,
                node.share.as_ref().unwrap(),
                old,
                request,
            )
        };
        self.online(meter, batch, first, task, &numbers, desk, party)
    }

    #[allow(clippy::too_many_arguments)]
    pub fn online(
        &mut self,
        meter: &mut Meter,
        batch: &mut Batch,
        first: usize,
        task: &Task,
        numbers: &[u8],
        desk: impl FnOnce(&mut Batch) -> Result<(Online, Vec<u8>), Abort>,
        party: impl Fn(&mut Node, &[u8]) -> Result<(Signing, Vec<u8>), Abort> + Sync,
    ) -> Result<Vec<Vec<u8>>, Findings> {
        if self.begin(meter, Phase::Online) - self.born > self.lifetime {
            self.nodes.iter_mut().for_each(|node| node.batch = None);
        }
        let places: Vec<usize> =
            task.group.points(&task.group.holders).iter().map(|&i| first + i as usize - 1).collect();
        let (mut desk, request) = meter.coordinator(|| desk(batch)).unwrap();
        let got = meter.round(&places, &mut self.nodes, To::All(&request), |_, node, request| {
            let (signing, first) = party(node, request)?;
            (node.signing, node.waits) = (Some(signing), true);
            Ok(first)
        });
        let mut messages = heard(got, true);
        let step = |node: &mut Node, bytes: &[u8]| {
            let (signing, batch) =
                (node.signing.as_mut().ok_or(Abort::OutOfTurn)?, node.batch.as_ref().ok_or(Abort::Task)?);
            let step = signing.round(batch, bytes)?;
            Ok(note(&mut node.waits, step, |_| ()))
        };
        loop {
            match meter.coordinator(|| desk.round(batch, &messages)) {
                Ok(Turn::Reply(reply)) => messages = self.answer(meter, &places, &reply, true, step),
                Ok(Turn::Done(signatures, reply)) => {
                    meter.attempts(numbers.len() as u64, signatures.len() as u64);
                    let late = if reply.private.is_empty() {
                        vec![]
                    } else {
                        self.answer(meter, &places, &reply, false, step)
                    };
                    let found = complaints(&task.group.committed(), &task.group.old, &late);
                    return if found.disputes.is_empty() { Ok(signatures) } else { Err(found) };
                }
                Err(Failure::Found(found)) => return Err(found),
                Err(_) => return Err(Findings::default()),
            }
        }
    }

    /// Signs messages 0, 1, .. on whole batches, one attempt at a time, and leaves out parties by the findings of each
    /// failure. It ends after this many batches have been spent, and gives the count of signatures and of failures.
    pub fn serve(
        &mut self,
        meter: &mut Meter,
        on: &Shared,
        first: usize,
        selector: &mut Selector,
        packs: bool,
        batches: usize,
    ) -> Option<(u64, usize)> {
        let (everyone, mut signed, mut failures, mut spent): (Vec<u8>, _, _, _) =
            ((1..=on.committee.n() as u8).collect(), 0u64, 0, 0);
        while spent < batches {
            // Failures that leave no finding could go on without end.
            (failures < 1_000).then_some(())?;
            let pick = selector.pick(&everyone)?;
            let (set, k, w) = if packs { selector.widen(&pick) } else { (pick.parties.clone(), 0, 0) };
            let task = Task::batch(on, &set, pick.attempts, k, w)?;
            let found = self.prepare(meter, on, first, task.clone()).and_then(|mut batch| {
                meter.attempts((task.attempts - batch.left().len()) as u64, 0);
                for number in batch.left() {
                    if self.count - self.born >= self.lifetime {
                        break;
                    }
                    let message = signed.to_le_bytes();
                    if let Some(signature) =
                        self.sign(meter, &mut batch, first, &task, &[number], &framed(b"", &message))?.first()
                    {
                        stock::assert_verifies(on.key.bytes(), b"", &message, signature);
                        meter.signed();
                        selector.signed();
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
