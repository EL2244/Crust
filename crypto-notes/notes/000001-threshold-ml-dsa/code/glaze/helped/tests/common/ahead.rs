//! The run of pools and signatures with helpers ahead, shared by tests, the demo and the benchmark.
use super::stock::Stock;
use super::{Fail, Source, deal_coins, keys, replies};
use glaze_helped::Abort;
use glaze_helped::ahead::{After, Approval, Committed, Coordinator, Pool, Shape};
use glaze_helped::key::{Group, Key};
use glaze_helped::rows::{Kind, Plan, Row};
use harness::meter::{Meter, Phase, To, all};
use harness::seed::Seeds;
use std::sync::Arc;

/// The plan of a row for both forms.
pub fn plan(row: &Row) -> Plan {
    Plan::ahead(row, 3, &keys::lists(row)).expect("a plan")
}

/// The holders and signers of pool number turn. On a ramp both move on in cyclic order.
pub fn sets(plan: &Plan, turn: usize) -> (Vec<usize>, Vec<usize>) {
    let b = &plan.row().base;
    if plan.row().kind != Kind::Ramp {
        return keys::sets(plan, turn);
    }
    let from = |count: usize| keys::members((0..count).map(|a| 1 << ((turn + a) % b.n)).sum());
    (from(b.t), from(b.active))
}

/// The holders of each pool of a run, and the signers of turn 0. The other holders help in turn, until all have
/// helped equally often.
pub fn helpers(plan: &Plan) -> (Vec<Vec<usize>>, Vec<usize>) {
    let (b, signers) = (&plan.row().base, sets(plan, 0).1);
    let others: Vec<_> = (0..b.n).filter(|i| !signers.contains(i)).collect();
    let f = b.t - b.active;
    let pools = (1..).find(|p| (p * f).is_multiple_of(others.len())).expect("a count");
    let set = |p: usize| {
        let helping = (0..f).map(|a| &others[(p * f + a) % others.len()]);
        keys::members(helping.chain(&signers).map(|i| 1 << i).sum())
    };
    ((0..pools).map(set).collect(), signers)
}

/// A ready pool: the coordinator, the signers by party, and the next block of a run with no stock.
pub struct Run {
    pub keys: Vec<Arc<Key>>,
    pub group: Arc<Group>,
    pub signers: Vec<usize>,
    pub shape: Shape,
    pub coordinator: Coordinator,
    pub pools: Vec<Option<Pool>>,
    pub next: usize,
    pub seeds: Seeds,
    pub number: u64,
    /// Attempts called and attempts committed.
    pub calls: u64,
    pub used: u64,
    /// Whether signers compute their values for a series before the message.
    pub ahead: bool,
    /// Whether a refusal ends the run. Otherwise the next series serves.
    pub strict: bool,
    pub refused: u64,
    pub stored: usize,
    /// Its blocks lie in different series, so that a call drops no commitment.
    pub stock: Stock<Committed>,
    /// Beside a stock, the committed blocks of each series. With or without one, all of them after a call.
    pub taken: Vec<usize>,
    /// The content of the last block that was revealed.
    pub content: [u8; 64],
}

fn own(p: &mut Option<Pool>) -> Result<&mut Pool, Abort> {
    p.as_mut().ok_or(Abort::Refused)
}

/// The approval that party i's application gives.
pub fn approval(key: &Key, i: usize, ctx: &[u8], msg: &[u8]) -> Approval {
    let (set, signers) = (key.set().to_vec(), key.active().to_vec());
    let (did, kid) = (key.group().did, key.group().kid);
    Approval { did, kid, set, signers, party: i, ctx: ctx.to_vec(), message: msg.to_vec() }
}

/// Makes a pool. change sees each holder's pool, by place, once it has a name. The engines always run, and dealt
/// coins take the place of their output.
pub fn pool(
    meter: &mut Meter,
    keys: &[Arc<Key>],
    shape: Shape,
    source: Source,
    seeds: Seeds,
    number: u64,
    change: &dyn Fn(usize, &mut Pool),
) -> Result<Run, Fail> {
    meter.begin(Phase::Offline);
    let (group, order, signers) =
        (keys[0].group().clone(), keys[0].order().to_vec(), keys[0].active().to_vec());
    let (mut c, request) =
        meter.coordinator(|| Coordinator::new(group.clone(), keys[0].set(), &signers, shape))?;
    let most = [shape.series, shape.blocks, shape.attempts];
    let named = meter.round_by_value(&order, keys.to_vec(), To::All(&request), |i, key, m| {
        Pool::name(key, m, most, &seeds.get("name", i, number))
    });
    let named = all(named).map_err(|(place, why)| Fail::Party("name", place, format!("{why:?}")))?;
    let mut pools: Vec<Option<Pool>> = (0..group.d.row.n).map(|_| None).collect();
    let mut fresh = Vec::new();
    for (place, (mut p, reply)) in named.into_iter().enumerate() {
        change(place, &mut p);
        pools[order[place]] = Some(p);
        fresh.push(reply);
    }
    let list = meter.coordinator(|| c.named(&fresh))?;
    let started = meter.round(&order, &mut pools, To::All(&list), |_, p, m| own(p)?.start(m));
    let mut sent = replies("start", started)?;
    let dealt = (source != Source::Engine).then(|| {
        let pid = pools[order[0]].as_ref().and_then(Pool::pid).expect("a name");
        deal_coins(keys, &pid, shape.layout(), source, &seeds.get("coins", 0, number))
    });
    let mut roots = loop {
        match meter.coordinator(|| c.engines(&sent))? {
            After::Engines(m) => {
                let step = |_, p: &mut Option<Pool>, m: &[u8]| own(p)?.engines(m);
                sent = replies("engines", meter.round(&order, &mut pools, To::Each(&m), step))?;
            }
            After::Roots(m) => {
                if let Some(masked) = dealt {
                    pools.iter_mut().flatten().for_each(|p| p.deal(masked.clone()));
                    c.deal(masked);
                }
                let step =
                    |i, p: &mut Option<Pool>, m: &[u8]| own(p)?.roots(m, &seeds.get("roots", i, number));
                break replies("roots", meter.round(&order, &mut pools, To::Each(&m), step))?;
            }
        }
    };
    roots.truncate(signers.len());
    let lists = meter.coordinator(|| c.rooted(&roots))?;
    let points = meter.round(&order, &mut pools, To::Each(&lists), |_, p, m| own(p)?.toss(m));
    let points = replies("toss", points)?;
    let toss = meter.coordinator(|| c.tossed(&points))?;
    let echo = replies("echo", meter.round(&order, &mut pools, To::All(&toss), |_, p, m| own(p)?.echo(m)))?;
    let tags = meter.coordinator(|| c.echoed(&echo))?;
    let done = meter.deliver(&signers, &mut pools, To::Each(&tags), |_, p, m| own(p)?.ready(m));
    all(done).map_err(|(place, why)| Fail::Party("ready", place, format!("{why:?}")))?;
    order[signers.len()..].iter().for_each(|&j| pools[j] = None);
    let stored = pools.iter().flatten().map(Pool::stored).max().unwrap_or(0);
    Ok(Run {
        keys: keys.to_vec(),
        group,
        signers,
        shape,
        coordinator: c,
        pools,
        next: 0,
        seeds,
        number,
        calls: 0,
        used: 0,
        ahead: false,
        strict: true,
        refused: 0,
        stored,
        stock: Stock::new(meter.of(Phase::Offline).sent.len()),
        taken: vec![0; shape.series],
        content: [0; 64],
    })
}

impl Run {
    /// Runs the next block. It gives a signature, or None if no attempt passes, the format fails or, unless the run is
    /// strict, a signer refuses. A call spends the series, so the next block then lies in another one.
    pub fn block(&mut self, meter: &mut Meter, ctx: &[u8], msg: &[u8]) -> Result<Option<Vec<u8>>, Fail> {
        let (b, block) = match self.stock.waiting.pop_front() {
            Some((b, block)) => (b, Ok(block)),
            None => {
                let b = self.pick().ok_or(Fail::Exhausted)?;
                (b, self.commit(meter, true, b))
            }
        };
        let (calls, each) = (self.calls, self.shape.blocks);
        let out = block.and_then(|block| self.steps(meter, b, block, ctx, msg));
        self.next = if self.calls == calls { b + 1 } else { (b / each + 1) * each };
        if self.calls != calls {
            self.taken[b / each] = each;
        }
        self.pools.iter_mut().flatten().for_each(|p| p.close(b));
        match out {
            Err(Fail::Party(..)) if !self.strict => {
                self.refused += 1;
                Ok(None)
            }
            out => out,
        }
    }

    /// The block to commit next. Beside a stock, it lies in the first series that has one left and none waiting.
    fn pick(&mut self) -> Option<usize> {
        let each = self.shape.blocks;
        if self.stock.size == 0 {
            return (self.next < self.shape.layout().blocks).then_some(self.next);
        }
        let free = |&x: &usize| self.taken[x] < each && self.stock.waiting.iter().all(|w| w.0 / each != x);
        let x = (0..self.shape.series).find(free)?;
        self.taken[x] += 1;
        Some(x * each + self.taken[x] - 1)
    }

    /// Fills the stock before a message.
    fn fill(&mut self, meter: &mut Meter) -> Result<(), Fail> {
        let first = self.used == 0 && self.stock.size > 0;
        let before: Vec<_> =
            self.pools.iter().map(|p| p.as_ref().filter(|_| first).map_or(0, Pool::stored)).collect();
        while self.stock.waiting.len() < self.stock.size {
            let Some(b) = self.pick() else { break };
            let block = self.commit(meter, false, b)?;
            self.stock.waiting.push_back((b, block));
        }
        if first {
            self.stored = self.stock.most(&before);
        }
        Ok(())
    }

    fn commit(&mut self, meter: &mut Meter, at_turn: bool, b: usize) -> Result<Committed, Fail> {
        let (c, a, pools, seeds, stock) =
            (&self.coordinator, &self.signers, &mut self.pools, self.seeds, &self.stock);
        let (count, each) = ((self.number << 16) + b as u64, self.shape.blocks);
        stock.open(meter, at_turn);
        let step = |i, p: &mut Option<Pool>, m: &[u8]| {
            stock.keep(i, || own(p)?.commit(m, &seeds.get("commit", i, count)))
        };
        let sent = replies("commit", meter.round(a, pools, To::All(&c.commit(b)), step))?;
        let block = meter.coordinator(|| c.committed(b, &sent))?;
        self.used += self.shape.attempts as u64;
        if self.ahead && b.is_multiple_of(each) {
            let done =
                meter.local(a, pools, |i, p| stock.keep(i, || own(p)?.ahead(b / each).map(|()| Vec::new())));
            done.into_iter().collect::<Result<Vec<_>, Abort>>()?;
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
        let (c, a, pools, seeds, key) =
            (&self.coordinator, &self.signers, &mut self.pools, self.seeds, &self.keys[0]);
        let count = (self.number << 16) + b as u64;
        meter.begin(Phase::Online);
        let (mut s, m) = meter.coordinator(|| c.reveal(block, ctx, msg))?;
        self.content = *s.content();
        let step = |i, p: &mut Option<Pool>, m: &[u8]| own(p)?.approve(m, &approval(key, i, ctx, msg));
        let sent = replies("reveal", meter.round(a, pools, To::All(&m), step))?;
        let m = meter.coordinator(|| c.revealed(&mut s, &sent))?;
        let step = |i, p: &mut Option<Pool>, m: &[u8]| own(p)?.score(m, &seeds.get("score", i, count));
        let sent = replies("score", meter.round(a, pools, To::All(&m), step))?;
        let (mut from, mut passed) = (0, 0);
        while let Some((k, _)) = c.scored(&mut s, &sent, from)? {
            (from, passed) = (k + 1, passed + 1);
        }
        meter.attempts(self.shape.attempts as u64, passed);
        let Some((_, m)) = meter.coordinator(|| c.scored(&mut s, &sent, 0))? else { return Ok(None) };
        self.calls += 1;
        let sent = replies("prove", meter.round(a, pools, To::All(&m), |_, p, m| own(p)?.prove(m)))?;
        let mut each = meter.coordinator(|| c.proved(&mut s, &sent))?;
        if self.shape.coin {
            let sent = replies("coin", meter.round(a, pools, To::Each(&each), |_, p, m| own(p)?.coin(m)))?;
            let m = meter.coordinator(|| c.coined(&mut s, &sent))?;
            let sent = replies("second", meter.round(a, pools, To::All(&m), |_, p, m| own(p)?.second(m)))?;
            each = meter.coordinator(|| c.folded(&mut s, &sent))?;
        }
        let sent = replies("open", meter.round(a, pools, To::Each(&each), |_, p, m| own(p)?.open(m)))?;
        let m = meter.coordinator(|| c.opened(&mut s, &sent))?;
        let sent = replies("answer", meter.round(a, pools, To::All(&m), |_, p, m| own(p)?.answer(m)))?;
        Ok(meter.coordinator(|| c.answered(s, &sent))?)
    }

    /// Runs blocks until one gives a signature, which the stock verifiers check.
    pub fn sign(&mut self, meter: &mut Meter, ctx: &[u8], msg: &[u8]) -> Result<Vec<u8>, Fail> {
        self.fill(meter)?;
        loop {
            if let Some(sig) = self.block(meter, ctx, msg)? {
                meter.signed_stock(&self.group.public.pk, ctx, msg, &sig);
                return Ok(sig);
            }
        }
    }
}
