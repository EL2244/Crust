//! The run of pools and signatures in the bound form. A signer can keep its requests, and a copy replays them.
use super::rig::{CTX, End, MSG};
use super::stock::Stock;
use super::{Fail, Names, Source, approval, deal_coins, replies};
use harness::meter::{Meter, Phase, To, all};
use harness::seed::Seeds;
use pingo::Abort;
use pingo::bound::{Coordinator, Form, Group, Key, Pool};
use pingo::coordinator::{After, Committed, Session};
use pingo::engine::{Coins, Layout};
use pingo::field::Fe;
use pingo::key;
use pingo::wire::Reader;
use std::sync::Arc;

/// The digest of the build that bind_as gives to dealt keys. Generated keys take keys::build.
pub const BUILD: [u8; 32] = [7; 32];

/// A step after Name.
#[derive(Clone)]
pub enum Step {
    Start,
    Coins,
    Roots,
    Listed,
    Dealt(Vec<u16>),
    Toss,
    Ready,
    Echo,
    Commit,
    Reveal(Vec<u8>, Vec<u8>),
    Score,
    Prove,
    Answer,
}

/// A step with its request and reply.
type Passed = (Step, Vec<u8>, Vec<u8>);

/// A signer's process.
pub struct Signer {
    pub key: Key,
    pub pool: Pool,
    /// The names, set and party that its application approves. A new pool has names and set of the first key until
    /// Run::file names others, and the number under which the driver calls it.
    pub filed: (Names, Vec<usize>, usize),
    name: (Vec<u8>, Layout, [u8; 64]),
    /// The source of the bytes of Commit, and the number under which it draws them.
    pub source: (Seeds, u64),
    /// The steps that passed, with request and reply, if they are kept.
    pub log: Option<Vec<Passed>>,
}

impl Signer {
    pub fn step(&mut self, step: &Step, m: &[u8]) -> Result<Vec<u8>, Abort> {
        let (p, key) = (&mut self.pool, &self.key);
        let out = match step {
            Step::Start => p.start(m),
            Step::Coins => p.coins(m),
            Step::Roots => p.roots(m),
            Step::Listed => p.start_dealt(m).map(|pid| pid.to_vec()),
            Step::Dealt(masked) => p.coins_dealt(Coins { masked: masked.clone(), digest: [0; 64] }),
            Step::Toss => p.toss(m),
            Step::Ready => p.ready(m),
            Step::Echo => p.echo(m).map(|()| Vec::new()),
            Step::Commit => {
                let (party, b) = (key.set()[key.place()], m.first().copied().unwrap_or(0) as u64);
                let b = b + 256 * m.get(1).copied().unwrap_or(0) as u64;
                p.commit(m, &self.source.0.get("commit", party, (self.source.1 << 16) + b))
            }
            Step::Reveal(ctx, msg) => {
                p.reveal_for(m, &approval(&self.filed.0, &self.filed.1, self.filed.2, ctx, msg))
            }
            Step::Score => p.score(m),
            Step::Prove => p.prove(m),
            Step::Answer => p.answer(m),
        }?;
        if let Some(log) = &mut self.log {
            log.push((step.clone(), m.to_vec(), out.clone()));
        }
        Ok(out)
    }

    /// A process in an earlier state: a start on the same bytes, and all requests again but the last count of them. It
    /// must send the same bytes.
    pub fn copy_before(&self, count: usize) -> Signer {
        let (log, (request, layout, fresh)) = (self.log.as_ref().expect("a log"), &self.name);
        let pool = Pool::name(&self.key, request, *layout, fresh).expect("a name").0;
        let (key, filed, name, source) =
            (self.key.clone(), self.filed.clone(), self.name.clone(), self.source);
        let mut out = Signer { key, pool, filed, name, source, log: Some(Vec::new()) };
        for (step, m, reply) in &log[..log.len() - count] {
            assert_eq!(out.step(step, m).as_ref(), Ok(reply), "a copy sends the same bytes");
        }
        out
    }

    pub fn copy(&self) -> Signer {
        self.copy_before(0)
    }
}

/// A ready pool: the coordinator, the signers by party, and the next block.
pub struct Run {
    pub group: Group,
    pub set: Vec<usize>,
    pub layout: Layout,
    pub coordinator: Coordinator,
    pub signers: Vec<Option<Signer>>,
    pub next: usize,
    pub calls: u64,
    pub ahead: bool,
    pub strict: bool,
    pub refused: u64,
    pub stored: usize,
    pub stock: Stock<Committed>,
}

/// The form under test: late binding in test files whose names begin with late.
pub fn form() -> Form {
    if env!("CARGO_CRATE_NAME").starts_with("late") { Form::Late } else { Form::Bound }
}

/// Keys of this form from dealt plain ones.
pub fn bind(keys: &[Arc<key::Key>]) -> Vec<Key> {
    bind_as(keys, form())
}

/// Keys of a bound form from dealt plain ones.
pub fn bind_as(keys: &[Arc<key::Key>], form: Form) -> Vec<Key> {
    keys.iter().map(|k| Key::dealt(k.clone(), form, &BUILD)).collect()
}

fn own(p: &mut Option<Signer>) -> Result<&mut Signer, Abort> {
    p.as_mut().ok_or(Abort::Refused)
}

fn round(
    meter: &mut Meter,
    name: &'static str,
    ids: &[usize],
    signers: &mut [Option<Signer>],
    to: To,
    step: Step,
) -> Result<Vec<Vec<u8>>, Fail> {
    replies(name, meter.round(ids, signers, to, |_, p, m| own(p)?.step(&step, m)))
}

/// Makes a pool. With logs, each signer keeps its requests.
pub fn pool(
    meter: &mut Meter,
    keys: &[Key],
    layout: Layout,
    source: Source,
    seeds: Seeds,
    number: u64,
    logs: bool,
) -> Result<Run, Fail> {
    pool_on(meter, keys, layout, source, seeds, [number; 2], logs)
}

/// The same, with a number for the bytes of the signers and one for those of the coordinator.
pub fn pool_on(
    meter: &mut Meter,
    keys: &[Key],
    layout: Layout,
    source: Source,
    seeds: Seeds,
    [number, asked]: [u64; 2],
    logs: bool,
) -> Result<Run, Fail> {
    meter.begin(Phase::Offline);
    let (group, set) = (keys[0].group(), keys[0].set().to_vec());
    let (mut c, request) = Coordinator::new(&group, &set, layout, &ct::open(seeds.get("request", 0, asked)))?;
    let named = meter.round_by_value(&set, keys.to_vec(), To::All(&request), |i, key, m| {
        let fresh = seeds.get("name", i, number);
        let (pool, out) = Pool::name(&key, m, layout, &fresh)?;
        let name = (m.to_vec(), layout, if logs { fresh } else { [0; 64] });
        let (filed, source) = (((group.values().did, *group.kid()), set.clone(), i), (seeds, number));
        Ok::<_, Abort>((Signer { key, pool, filed, name, source, log: logs.then(Vec::new) }, out))
    });
    let named = all(named).map_err(|(place, why)| Fail::Party("name", place, format!("{why:?}")))?;
    let mut signers: Vec<Option<Signer>> = (0..group.values().d.row.n).map(|_| None).collect();
    let mut fresh = Vec::new();
    for (place, (p, reply)) in named.into_iter().enumerate() {
        signers[set[place]] = Some(p);
        fresh.push(reply);
    }
    let list = meter.coordinator(|| c.named(&fresh))?;
    let roots = if source == Source::Engine {
        let mut sent = round(meter, "start", &set, &mut signers, To::All(&list), Step::Start)?;
        loop {
            match meter.coordinator(|| c.coins(&sent))? {
                After::Coins(m) => {
                    sent = round(meter, "coins", &set, &mut signers, To::All(&m), Step::Coins)?
                }
                After::Roots(m) => {
                    break round(meter, "roots", &set, &mut signers, To::Each(&m), Step::Roots)?;
                }
            }
        }
    } else {
        let named =
            meter.deliver(&set, &mut signers, To::All(&list), |_, p, m| own(p)?.step(&Step::Listed, m));
        let pid = all(named).map_err(|(place, why)| Fail::Party("start", place, format!("{why:?}")))?;
        let plain: Vec<_> = keys.iter().map(|k| k.plain().clone()).collect();
        let pid = pid[0][..].try_into().expect("a name");
        let masked = deal_coins(&plain, &pid, layout, source, &seeds.get("coins", 0, number));
        c.coins_dealt(Coins { masked: masked.clone(), digest: [0; 64] });
        round(meter, "roots", &set, &mut signers, To::All(&[]), Step::Dealt(masked))?
    };
    let lists = meter.coordinator(|| c.rooted(&roots))?;
    let points = round(meter, "toss", &set, &mut signers, To::Each(&lists), Step::Toss)?;
    let toss = meter.coordinator(|| c.tossed(&points))?;
    let done = if group.form() == Form::Late {
        let tags = round(meter, "ready", &set, &mut signers, To::All(&toss), Step::Ready)?;
        let each = meter.coordinator(|| c.echoed(&tags))?;
        meter.deliver(&set, &mut signers, To::Each(&each), |_, p, m| own(p)?.step(&Step::Echo, m))
    } else {
        meter.deliver(&set, &mut signers, To::All(&toss), |_, p, m| own(p)?.step(&Step::Ready, m))
    };
    all(done).map_err(|(place, why)| Fail::Party("ready", place, format!("{why:?}")))?;
    let stored = signers.iter().flatten().map(|p| p.pool.stored()).max().unwrap_or(0);
    let (next, calls, ahead, strict, refused) = (0, 0, false, true, 0);
    let stock = Stock::new(signers.len());
    Ok(Run {
        group,
        set,
        layout,
        coordinator: c,
        signers,
        next,
        calls,
        ahead,
        strict,
        refused,
        stored,
        stock,
    })
}

impl Run {
    /// Takes the names and set of all approvals from the record of the applications.
    pub fn file(&mut self, names: &Names, set: &[usize]) {
        self.signers.iter_mut().flatten().for_each(|p| (p.filed.0, p.filed.1) = (*names, set.to_vec()));
    }

    /// Runs the next block on a message, as the plain run does.
    pub fn block(&mut self, meter: &mut Meter, ctx: &[u8], msg: &[u8]) -> Result<Option<Vec<u8>>, Fail> {
        let (b, block) = match self.stock.waiting.pop_front() {
            Some((b, block)) => (b, Ok(block)),
            None if self.next == self.layout.blocks => return Err(Fail::Exhausted),
            None => {
                self.next += 1;
                (self.next - 1, self.commit(meter, true, self.next - 1))
            }
        };
        let out = block.and_then(|block| self.steps(meter, b, block, ctx, msg));
        self.signers
            .iter_mut()
            .flatten()
            .for_each(|p| ct::watch_stack((Phase::Online as usize, 8), || p.pool.close(b)));
        match out {
            Err(Fail::Party(..)) if !self.strict => {
                self.refused += 1;
                Ok(None)
            }
            out => out,
        }
    }

    /// Fills the stock before a message.
    fn fill(&mut self, meter: &mut Meter) -> Result<(), Fail> {
        let first = self.next == 0 && self.stock.size > 0;
        let before: Vec<_> = self
            .signers
            .iter()
            .map(|p| p.as_ref().filter(|_| first).map_or(0, |p| p.pool.stored()))
            .collect();
        while self.stock.waiting.len() < self.stock.size && self.next < self.layout.blocks {
            let block = self.commit(meter, false, self.next)?;
            self.stock.waiting.push_back((self.next, block));
            self.next += 1;
        }
        if first {
            self.stored = self.stock.most(&before);
        }
        Ok(())
    }

    fn commit(&mut self, meter: &mut Meter, at_turn: bool, b: usize) -> Result<Committed, Fail> {
        let (c, set, signers, stock) = (&self.coordinator, &self.set, &mut self.signers, &self.stock);
        let active: Vec<usize> = c.actives(b).iter().map(|&p| set[p]).collect();
        stock.open(meter, at_turn);
        let step = |i, p: &mut Option<Signer>, m: &[u8]| stock.keep(i, || own(p)?.step(&Step::Commit, m));
        let sent = replies("commit", meter.round(&active, signers, To::All(&c.commit(b)), step))?;
        let block = meter.coordinator(|| c.committed(b, &sent))?;
        if self.ahead {
            let step =
                |i, p: &mut Option<Signer>| stock.keep(i, || own(p)?.pool.ahead(b).map(|()| Vec::new()));
            meter.local(set, signers, step).into_iter().collect::<Result<Vec<_>, Abort>>()?;
        }
        Ok(block)
    }

    fn steps(
        &mut self,
        meter: &mut Meter,
        b: usize,
        block: Committed,
        ctx: &[u8],
        msg: &[u8],
    ) -> Result<Option<Vec<u8>>, Fail> {
        let (c, set, signers) = (&self.coordinator, &self.set, &mut self.signers);
        let active: Vec<usize> = c.actives(b).iter().map(|&p| set[p]).collect();
        meter.begin(Phase::Online);
        let (mut s, each) = meter.coordinator(|| c.reveal(block, ctx, msg))?;
        let step = Step::Reveal(ctx.to_vec(), msg.to_vec());
        let sent = round(meter, "reveal", set, signers, To::Each(&each), step)?;
        let each = meter.coordinator(|| c.revealed(&mut s, &sent))?;
        let sent = round(meter, "score", &active, signers, To::Each(&each), Step::Score)?;
        let (mut from, mut passed) = (0, 0);
        while let Some((k, _)) = c.scored_from(&mut s, &sent, from)? {
            (from, passed) = (k + 1, passed + 1);
        }
        meter.attempts(self.layout.attempts as u64, passed);
        let Some((_, each)) = meter.coordinator(|| c.scored_from(&mut s, &sent, 0))? else { return Ok(None) };
        self.calls += 1;
        let sent = round(meter, "prove", set, signers, To::Each(&each), Step::Prove)?;
        let Some(each) = meter.coordinator(|| c.proved(&mut s, &sent))? else {
            return Err(Fail::Party("prove", 0, "zeros".into()));
        };
        let sent = round(meter, "answer", set, signers, To::Each(&each), Step::Answer)?;
        Ok(meter.coordinator(|| c.answered(s, &sent))?)
    }

    /// Runs blocks until one gives a signature, which the stock verifiers check.
    pub fn sign(&mut self, meter: &mut Meter, ctx: &[u8], msg: &[u8]) -> Result<Vec<u8>, Fail> {
        self.fill(meter)?;
        loop {
            if let Some(sig) = self.block(meter, ctx, msg)? {
                meter.signed_stock(&self.group.values().public.pk, ctx, msg, &sig);
                return Ok(sig);
            }
        }
    }
}

/// A ready pool on the small key, with coins from the given source, and with logs.
pub fn ready(blocks: usize, attempts: usize, source: Source) -> Run {
    ready_as(form(), blocks, attempts, source)
}

/// The same in a named form.
pub fn ready_as(form: Form, blocks: usize, attempts: usize, source: Source) -> Run {
    let (keys, layout) = (bind_as(super::rig::small(), form), Layout { blocks, attempts });
    pool(&mut Meter::new(7), &keys, layout, source, Seeds::Fixed("rig"), 0, true).expect("a pool")
}

/// A pool of two blocks of two attempts, each of which passes.
pub fn passing() -> Run {
    ready(2, 2, Source::Middle(0))
}

/// Reveal on the message of the tests.
pub fn reveal() -> Step {
    Step::Reveal(CTX.to_vec(), MSG.to_vec())
}

impl Run {
    pub fn at(&mut self, place: usize) -> &mut Signer {
        self.signers[self.set[place]].as_mut().unwrap()
    }

    /// One step at all places.
    pub fn all(&mut self, step: &Step, each: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Abort> {
        (0..self.set.len()).map(|p| self.at(p).step(step, &each[p])).collect()
    }

    /// One step at the active signers of a block, with requests by slot.
    pub fn active(&mut self, b: usize, step: &Step, each: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Abort> {
        let actives = self.coordinator.actives(b);
        actives.iter().zip(each).map(|(&p, m)| self.at(p).step(step, m)).collect()
    }

    pub fn commits(&mut self, b: usize) -> Vec<Vec<u8>> {
        let each = vec![self.coordinator.commit(b); self.set.len()];
        self.active(b, &Step::Commit, &each).expect("commit")
    }

    pub fn before_reveal(&mut self, b: usize) -> (Session, Vec<Vec<u8>>) {
        let sent = self.commits(b);
        let block = self.coordinator.committed(b, &sent).unwrap();
        self.coordinator.reveal(block, CTX, MSG).unwrap()
    }

    /// The requests of Score by slot.
    pub fn before_score(&mut self, b: usize) -> (Session, Vec<Vec<u8>>) {
        let (mut s, each) = self.before_reveal(b);
        let sent = self.all(&reveal(), &each).expect("reveal");
        let each = self.coordinator.revealed(&mut s, &sent).unwrap();
        (s, each)
    }

    /// The scores by slot.
    pub fn scored(&mut self, b: usize) -> (Session, Vec<Vec<u8>>) {
        let (s, each) = self.before_score(b);
        let sent = self.active(b, &Step::Score, &each).expect("score");
        (s, sent)
    }

    /// The requests of Prove by place, for the first attempt that passes.
    pub fn before_prove(&mut self, b: usize) -> (Session, Vec<Vec<u8>>) {
        let (mut s, sent) = self.scored(b);
        let (_, each) = self.coordinator.scored_from(&mut s, &sent, 0).unwrap().expect("an attempt passes");
        (s, each)
    }

    /// The requests of Answer by place.
    pub fn before_answer(&mut self, b: usize) -> (Session, Vec<Vec<u8>>) {
        let (mut s, each) = self.before_prove(b);
        let sent = self.all(&Step::Prove, &each).expect("prove");
        let each = self.coordinator.proved(&mut s, &sent).unwrap().expect("proofs");
        (s, each)
    }

    /// What the replies to Answer give. A signature must pass the stock verifiers.
    pub fn end(&mut self, b: usize, s: Session, replies: &[Vec<u8>]) -> End {
        let keepers = &self.coordinator.actives(b)[..self.group.values().d.row.f + 1];
        let part = |r: &Vec<u8>, m: usize| Reader::new(&r[32 * m..]).field().unwrap();
        let sum = |m: usize| replies.iter().fold(Fe::ZERO, |s, r| s + part(r, m));
        let opened = (0..keepers.len())
            .map(|m| self.at(keepers[m]).key.plain().seeds.locks(s.view(), keepers).own == Some(sum(m)))
            .collect();
        let signature = self.coordinator.answered(s, replies).unwrap();
        if let Some(sig) = &signature {
            harness::stock::assert_verifies(&self.group.values().public.pk, CTX, MSG, sig);
        }
        End { opened, signature }
    }

    /// A whole block in which an attempt passes.
    pub fn whole(&mut self, b: usize) -> End {
        let (s, each) = self.before_answer(b);
        let replies = self.all(&Step::Answer, &each).expect("answer");
        self.end(b, s, &replies)
    }
}
