//! The run of pools and signatures through the coordinator, shared by tests, the demo and the benchmark.
pub mod ahead;
pub mod dealt;
pub mod keys;
pub mod rig;
#[path = "../../../shared/tests/common/stock.rs"]
pub mod stock;

use glaze::draw::Draw;
use glaze_helped::coordinator::{After, Committed, Coordinator};
use glaze_helped::key::{Group, Key, Outside, Store};
use glaze_helped::session::{Approval, Pool};
use glaze_helped::{Abort, Layout};
use harness::meter::{Meter, Phase, Replies, To, all};
use harness::seed::Seeds;
use pingo::hash::Digest;
use pingo::seeds::mask_of;
use pingo::{coin, names};
use rayon::prelude::*;
use std::sync::Arc;
use stock::Stock;

/// Why a run ended with no signature.
#[derive(Debug)]
pub enum Fail {
    /// A step at which a party gave no reply: the step, the party's place in the round and what it said.
    Party(&'static str, usize, String),
    /// The coordinator could not read the replies.
    Coordinator(Abort),
    /// No block of the pool gave a signature.
    Exhausted,
}

impl From<Abort> for Fail {
    fn from(a: Abort) -> Fail {
        Fail::Coordinator(a)
    }
}

fn replies(step: &'static str, r: Replies<Abort>) -> Result<Vec<Vec<u8>>, Fail> {
    all(r).map_err(|(place, why)| Fail::Party(step, place, format!("{why:?}")))
}

/// Where the coins of a pool come from.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Source {
    /// The signers' engine.
    Engine,
    /// A dealer that knows all seeds. Its messages are not counted.
    Dealer,
    /// A dealer whose coins all lie this many steps from the middle of the window. At zero each attempt passes.
    Middle(i32),
}

/// A ready pool: the coordinator, the signers by party, and the next block.
pub struct Run {
    pub keys: Vec<Arc<Key>>,
    pub group: Arc<Group>,
    /// The signer set, rising, and its parties by place.
    pub set: Vec<usize>,
    pub order: Vec<usize>,
    pub layout: Layout,
    pub coordinator: Coordinator,
    pub pools: Vec<Option<Pool>>,
    pub next: usize,
    pub seeds: Seeds,
    pub number: u64,
    /// Attempts called, at most one for each block.
    pub calls: u64,
    /// Whether signers compute their points of leaf masks before the message.
    pub ahead: bool,
    /// Whether a refusal ends the run, as tests want. Otherwise the block is closed and the next one serves.
    pub strict: bool,
    /// Blocks that ended at a refusal.
    pub refused: u64,
    /// The bytes that the ready pool, with its stock, kept in memory at its busiest signer.
    pub stored: usize,
    pub stock: Stock<Committed>,
}

/// The masked coins of a pool, as a dealer that knows all seeds makes them.
pub fn deal_coins(
    keys: &[Arc<Key>],
    pid: &Digest,
    layout: Layout,
    source: Source,
    seed: &[u8; 32],
) -> Vec<u16> {
    let (g, d) = (keys[0].group(), &keys[0].group().d);
    let mut r = Draw::new("pingo/dealt-coins", &[seed]);
    let count = layout.blocks * layout.attempts;
    let draw = |_| match source {
        Source::Middle(off) => ((d.low + d.high) as i32 / 2 + off).rem_euclid(8192) as u16,
        _ => coin::draw(&mut r, d),
    };
    let coins: Vec<u16> = (0..count).map(draw).collect();
    let masks: Vec<Vec<u16>> = (0..layout.blocks)
        .into_par_iter()
        .map(|b| {
            let mut sum = vec![0u16; layout.attempts];
            for (slot, &p) in g.actives(b).iter().enumerate() {
                let sums =
                    keys[p].seeds().bit_sums(&names::input(pid, &[b]), d.row.active, slot, layout.attempts);
                let sums = zeroize::Zeroizing::new(sums);
                sum.iter_mut().zip(sums.iter()).for_each(|(x, s)| *x = x.wrapping_add(mask_of(s)));
            }
            sum
        })
        .collect();
    coins.iter().zip(masks.concat()).map(|(e, m)| ct::open(e.wrapping_add(m) & 8191)).collect()
}

/// The approval that party i's application gives for a message under the description and key of a group, and a set.
/// A host takes did from its trusted description, as the sample host does.
pub fn approval(g: &Group, set: &[usize], i: usize, ctx: &[u8], msg: &[u8]) -> Approval {
    Approval { did: g.did, kid: g.kid, set: set.to_vec(), party: i, ctx: ctx.to_vec(), message: msg.to_vec() }
}

fn own(p: &mut Option<Pool>) -> Result<&mut Pool, Abort> {
    p.as_mut().ok_or(Abort::Refused)
}

/// Makes a pool. change sees each signer's pool, by place, once it has a name.
pub fn pool(
    meter: &mut Meter,
    keys: &[Arc<Key>],
    layout: Layout,
    source: Source,
    seeds: Seeds,
    number: u64,
    change: &dyn Fn(usize, &mut Pool),
) -> Result<Run, Fail> {
    meter.begin(Phase::Offline);
    let (group, set) = (keys[0].group().clone(), keys[0].order().to_vec());
    let (mut c, request) =
        meter.coordinator(|| Coordinator::new(group.clone(), keys[0].set(), keys[0].active(), layout))?;
    let named = meter.round_by_value(&set, keys.to_vec(), To::All(&request), |i, key, m| {
        Pool::name(key, m, layout, &seeds.get("name", i, number))
    });
    let named = all(named).map_err(|(place, why)| Fail::Party("name", place, format!("{why:?}")))?;
    let mut pools: Vec<Option<Pool>> = (0..group.d.row.n).map(|_| None).collect();
    let mut fresh = Vec::new();
    for (place, (mut p, reply)) in named.into_iter().enumerate() {
        change(place, &mut p);
        pools[set[place]] = Some(p);
        fresh.push(reply);
    }
    let list = meter.coordinator(|| c.named(&fresh))?;
    let roots = if source == Source::Engine {
        let mut sent =
            replies("start", meter.round(&set, &mut pools, To::All(&list), |_, p, m| own(p)?.start(m)))?;
        loop {
            match meter.coordinator(|| c.coins(&sent))? {
                After::Coins(m) => {
                    let step = |_, p: &mut Option<Pool>, m: &[u8]| own(p)?.coins(m);
                    sent = replies("coins", meter.round(&set, &mut pools, To::All(&m), step))?;
                }
                After::Roots(m) => {
                    let step =
                        |i, p: &mut Option<Pool>, m: &[u8]| own(p)?.roots(m, &seeds.get("roots", i, number));
                    break replies("roots", meter.round(&set, &mut pools, To::Each(&m), step))?;
                }
            }
        }
    } else {
        {
            let named = meter.deliver(&set, &mut pools, To::All(&list), |_, p, m| own(p)?.start_dealt(m));
            let pid = all(named).map_err(|(place, why)| Fail::Party("start", place, format!("{why:?}")))?[0];
            let masked = deal_coins(keys, &pid, layout, source, &seeds.get("coins", 0, number));
            let coins = || pingo::engine::Coins { masked: masked.clone(), digest: [0; 64] };
            c.coins_dealt(coins());
            let fresh = |i| seeds.get("roots", i, number);
            let step = |i, p: &mut Option<Pool>, _: &[u8]| own(p)?.coins_dealt(coins(), &fresh(i));
            replies("roots", meter.round(&set, &mut pools, To::All(&[]), step))?
        }
    };
    let lists = meter.coordinator(|| c.rooted(&roots))?;
    let points = replies("toss", meter.round(&set, &mut pools, To::Each(&lists), |_, p, m| own(p)?.toss(m)))?;
    let toss = meter.coordinator(|| c.tossed(&points))?;
    let done = meter.deliver(&set, &mut pools, To::All(&toss), |_, p, m| own(p)?.ready(m));
    all(done).map_err(|(place, why)| Fail::Party("ready", place, format!("{why:?}")))?;
    let stored = pools.iter().flatten().map(Pool::stored).max().unwrap_or(0);
    Ok(Run {
        keys: keys.to_vec(),
        group,
        set: keys[0].set().to_vec(),
        order: set,
        layout,
        coordinator: c,
        pools,
        next: 0,
        seeds,
        number,
        calls: 0,
        ahead: false,
        strict: true,
        refused: 0,
        stored,
        stock: Stock::new(meter.of(Phase::Offline).sent.len()),
    })
}

/// What is to be signed, and who approves it. stores serves the approvers outside the signer set.
#[derive(Clone, Copy)]
pub struct Task<'a> {
    pub approvers: u64,
    pub stores: &'a [Store],
    pub ctx: &'a [u8],
    pub msg: &'a [u8],
}

/// Approval keys from outside that the coordinator keeps for one message, by party.
pub type Kept = Vec<Vec<u8>>;

impl Run {
    /// Runs the next block. It gives a signature, or None if no attempt passes, the format fails or, unless the run is
    /// strict, a signer refuses. Each signer closes the block in all cases.
    pub fn block(&mut self, meter: &mut Meter, task: Task, kept: &mut Kept) -> Result<Option<Vec<u8>>, Fail> {
        let (b, block) = match self.stock.waiting.pop_front() {
            Some((b, block)) => (b, Ok(block)),
            None if self.next == self.layout.blocks => return Err(Fail::Exhausted),
            None => {
                self.next += 1;
                (self.next - 1, self.commit(meter, true, self.next - 1))
            }
        };
        let out = block.and_then(|block| self.steps(meter, b, block, task, kept));
        self.pools.iter_mut().flatten().for_each(|p| p.close(b));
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
        let before: Vec<_> =
            self.pools.iter().map(|p| p.as_ref().filter(|_| first).map_or(0, Pool::stored)).collect();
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
        let (c, order, pools, seeds, stock) =
            (&self.coordinator, &self.order, &mut self.pools, self.seeds, &self.stock);
        let active: Vec<usize> = c.actives(b).iter().map(|&p| order[p]).collect();
        let count = (self.number << 16) + b as u64;
        stock.open(meter, at_turn);
        let step = |i, p: &mut Option<Pool>, m: &[u8]| {
            stock.keep(i, || own(p)?.commit(m, &seeds.get("commit", i, count)))
        };
        let sent = replies("commit", meter.round(&active, pools, To::All(&c.commit(b)), step))?;
        let block = meter.coordinator(|| c.committed(b, &sent))?;
        if self.ahead {
            let done =
                meter.local(order, pools, |i, p| stock.keep(i, || own(p)?.ahead(b).map(|()| Vec::new())));
            done.into_iter().collect::<Result<Vec<_>, Abort>>()?;
        }
        Ok(block)
    }

    fn steps(
        &mut self,
        meter: &mut Meter,
        b: usize,
        block: Committed,
        task: Task,
        kept: &mut Kept,
    ) -> Result<Option<Vec<u8>>, Fail> {
        let (c, order, pools, seeds) = (&self.coordinator, &self.order, &mut self.pools, self.seeds);
        let active: Vec<usize> = c.actives(b).iter().map(|&p| order[p]).collect();
        let count = (self.number << 16) + b as u64;
        meter.begin(Phase::Online);
        let (mut s, each) = meter.coordinator(|| c.reveal(block, task.approvers, task.ctx, task.msg))?;
        // One round asks all signers, and each approver outside whose keys are not kept yet.
        let (g, set, n) = (&self.group, &self.set, pools.len());
        kept.resize(n, Vec::new());
        let inside = order.iter().copied().zip(each);
        let away = |i: &usize| (task.approvers >> i) & 1 == 1 && !set.contains(i);
        let outside = (0..n).filter(away).filter(|&i| kept[i].is_empty()).map(|i| (i, c.keepers(b)));
        let (asked, each): (Vec<_>, Vec<_>) = inside.chain(outside).unzip();
        let step = |i: usize, p: &mut Option<Pool>, m: &[u8]| match p {
            Some(p) if (task.approvers >> i) & 1 == 1 => {
                p.approve(m, &approval(g, set, i, task.ctx, task.msg))
            }
            Some(p) => p.help(m),
            None => {
                let (ctx, message) = (task.ctx.to_vec(), task.msg.to_vec());
                task.stores[i].approve(m, &Outside { did: g.did, kid: g.kid, party: i, ctx, message })
            }
        };
        let sent = replies("reveal", meter.round(&asked, pools, To::Each(&each), step))?;
        let mut by_party = kept.clone();
        asked.iter().zip(sent).for_each(|(&i, m)| by_party[i] = m);
        (0..n).filter(away).for_each(|i| kept[i] = by_party[i].clone());
        let request = meter.coordinator(|| c.revealed(&mut s, &by_party))?;
        if !meter.coordinator(|| c.opened(&s)) {
            kept.clear();
            return Ok(None);
        }
        let step = |i, p: &mut Option<Pool>, m: &[u8]| own(p)?.score(m, &seeds.get("score", i, count));
        let sent = replies("score", meter.round(&active, pools, To::All(&request), step))?;
        // An attempt counts as passed if the coordinator can call it: its sum lies in the window, and it has a pick.
        let (mut from, mut passed) = (0, 0);
        while let Some((k, _)) = c.scored_from(&mut s, &sent, from)? {
            (from, passed) = (k + 1, passed + 1);
        }
        meter.attempts(self.layout.attempts as u64, passed);
        let Some((_, request)) = meter.coordinator(|| c.scored(&mut s, &sent))? else { return Ok(None) };
        self.calls += 1;
        let sent =
            replies("prove", meter.round(&active, pools, To::All(&request), |_, p, m| own(p)?.prove(m)))?;
        let each = meter.coordinator(|| c.proved(&mut s, &sent))?;
        let sent =
            replies("answer", meter.round(order, pools, To::Each(&each), |_, p, m| own(p)?.answer(m)))?;
        Ok(meter.coordinator(|| c.answered(s, &sent))?)
    }

    /// Runs blocks until one gives a signature, which the stock verifiers check.
    pub fn sign(&mut self, meter: &mut Meter, task: Task) -> Result<Vec<u8>, Fail> {
        let mut kept = Kept::new();
        self.fill(meter)?;
        loop {
            if let Some(sig) = self.block(meter, task, &mut kept)? {
                meter.signed_stock(&self.group.public.pk, task.ctx, task.msg, &sig);
                return Ok(sig);
            }
        }
    }
}
