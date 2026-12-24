//! The run of pools and signatures on dealt masks through the coordinator.
use super::stock::Stock;
use super::{Fail, Source, approval, replies};
use glaze::draw::Draw;
use glaze_helped::dealt::coordinator::{After, Committed, Coordinator};
use glaze_helped::dealt::engine::{Passed, owned};
use glaze_helped::dealt::gf;
use glaze_helped::dealt::session::Pool;
use glaze_helped::key::Group;
use glaze_helped::key::Store;
use glaze_helped::key::dealt::Key;
use glaze_helped::rows::{Plan, find_dealt};
use glaze_helped::{Abort, Layout};
use harness::meter::{Meter, Phase, To, all};
use harness::seed::Seeds;
use pingo::coin;
use pingo::engine::Coins;
use rayon::prelude::*;
use std::sync::Arc;

/// The plan for n holders, cells of these bits, f + 1 approvers and a receivers on a key.
pub fn plan(n: usize, cell: u32, a: usize) -> Plan {
    Plan::dealt(&find_dealt(n, cell).expect("a row"), n / 2 + 1, a).expect("a plan")
}

/// The keys of all holders.
pub fn keys(stores: &[Store]) -> Result<Vec<Arc<Key>>, Abort> {
    stores.par_iter().map(|s| s.dealt_key().map(Arc::new)).collect()
}

/// The keys of the first dealt key that passes its check.
pub fn dealt(plan: &Plan, seeds: Seeds) -> Vec<Arc<Key>> {
    let one = |s| keys(&super::keys::deal(plan, &seeds.get("deal", 0, s)).ok()?.0).ok();
    (0..8).find_map(one).expect("a key passes its check")
}

/// What the engine would give each signer, from a dealer.
pub fn deal_coins(g: &Group, layout: Layout, source: Source, seed: &[u8; 32]) -> Vec<Passed> {
    let (d, mut r) = (&g.d, Draw::new("pingo/dealt-coins", &[seed]));
    let (t, count) = (d.row.t, owned(layout));
    let own: Vec<Vec<u8>> = (0..t).map(|_| (0..count).map(|_| r.u64() as u8 & 1).collect()).collect();
    let mut points = vec![vec![vec![0u8; count]; t]; t];
    for p in 0..t {
        for x in 0..count {
            let above: Vec<u8> = (0..d.row.f).map(|_| r.u64() as u8 & 31).collect();
            for j in 0..t {
                let high = above.iter().fold(0, |y, &c| gf::mul(y ^ c, j as u8 + 1));
                points[j][p][x] = high ^ own[p][x];
            }
        }
    }
    let mask = |p: usize, k: usize| (0..13).map(|l| (own[p][13 * k + l] as u16) << l).sum::<u16>();
    let masked: Vec<u16> = (0..layout.count())
        .map(|k| {
            let e = match source {
                Source::Middle(off) => ((d.low + d.high) as i32 / 2 + off).rem_euclid(8192) as u16,
                _ => coin::draw(&mut r, d),
            };
            ct::open((0..t).fold(e, |x, p| x.wrapping_add(mask(p, k))) & 8191)
        })
        .collect();
    let coins = || Coins { masked: masked.clone(), digest: [0; 64] };
    points.into_iter().zip(own.clone()).map(|(points, own)| Passed { coins: coins(), own, points }).collect()
}

/// A ready pool: the coordinator, the signers by party, and the next block.
pub struct Run {
    pub group: Arc<Group>,
    pub all: Vec<usize>,
    pub layout: Layout,
    pub coordinator: Coordinator,
    pub pools: Vec<Pool>,
    pub next: usize,
    pub seeds: Seeds,
    pub number: u64,
    /// Attempts called, at most one for each block.
    pub calls: u64,
    /// Whether signers form their drafts before the message.
    pub ahead: bool,
    /// Whether a refusal ends the run, as tests want. Otherwise the block is closed and the next one serves.
    pub strict: bool,
    /// Blocks that ended at a refusal.
    pub refused: u64,
    /// The bytes that the ready pool, with its stock, kept in memory at its busiest signer.
    pub stored: usize,
    pub stock: Stock<Committed>,
}

/// Makes a pool. change sees each signer's pool once it has a name.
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
    let (group, everyone): (_, Vec<usize>) = (keys[0].group().clone(), (0..keys.len()).collect());
    let (mut c, request) = meter.coordinator(|| Coordinator::new(group.clone(), layout))?;
    let named = meter.round_by_value(&everyone, keys.to_vec(), To::All(&request), |i, key, m| {
        Pool::name(key, m, layout, &seeds.get("name", i, number))
    });
    let named = all(named).map_err(|(place, why)| Fail::Party("name", place, format!("{why:?}")))?;
    let (mut pools, fresh): (Vec<_>, Vec<_>) = named.into_iter().unzip();
    pools.iter_mut().enumerate().for_each(|(i, p)| change(i, p));
    let list = meter.coordinator(|| c.named(&fresh))?;
    let fresh = |what, i| seeds.get(what, i, number);
    let roots = if source == Source::Engine {
        let mut sent =
            replies("start", meter.round(&everyone, &mut pools, To::All(&list), |_, p, m| p.start(m)))?;
        loop {
            match meter.coordinator(|| c.coins(&sent))? {
                After::Coins(m) => {
                    let step = |i, p: &mut Pool, m: &[u8]| p.coins(m, &fresh("note", i));
                    sent = replies("coins", meter.round(&everyone, &mut pools, To::Each(&m), step))?;
                }
                After::Roots(m) => {
                    let step =
                        |i, p: &mut Pool, m: &[u8]| p.roots(m, &fresh("roots", i), &fresh("opening", i));
                    break replies("roots", meter.round(&everyone, &mut pools, To::Each(&m), step))?;
                }
            }
        }
    } else {
        let named = meter.deliver(&everyone, &mut pools, To::All(&list), |_, p, m| p.start_dealt(m));
        all(named).map_err(|(place, why)| Fail::Party("start", place, format!("{why:?}")))?;
        let dealt = deal_coins(&group, layout, source, &seeds.get("coins", 0, number));
        c.coins_dealt(Coins { masked: dealt[0].coins.masked.clone(), digest: [0; 64] });
        let both = pools.into_iter().zip(dealt).collect();
        let moves =
            meter.round_by_value(&everyone, both, To::All(&[]), |i, (mut p, passed): (Pool, _), _| {
                let out = p.coins_dealt(passed, &fresh("roots", i), &fresh("opening", i))?;
                Ok::<_, Abort>((p, out))
            });
        let moved = all(moves).map_err(|(place, why)| Fail::Party("roots", place, format!("{why:?}")))?;
        let sent;
        (pools, sent) = moved.into_iter().unzip();
        sent
    };
    let each = meter.coordinator(|| c.rooted(&roots))?;
    let sent = replies("toss", meter.round(&everyone, &mut pools, To::Each(&each), |_, p, m| p.toss(m)))?;
    let list = meter.coordinator(|| c.tossed(&sent))?;
    let step = |i, p: &mut Pool, m: &[u8]| p.link(m, &fresh("link", i));
    let sent = replies("link", meter.round(&everyone, &mut pools, To::All(&list), step))?;
    let each = meter.coordinator(|| c.linked(&sent))?;
    let done = meter.deliver(&everyone, &mut pools, To::Each(&each), |_, p, m| p.ready(m));
    all(done).map_err(|(place, why)| Fail::Party("ready", place, format!("{why:?}")))?;
    let stored = pools.iter().map(Pool::stored).max().unwrap_or(0);
    Ok(Run {
        group,
        all: everyone,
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

impl Run {
    /// Runs the next block. It gives a signature, or None if no attempt passes, the format fails or, unless the run is
    /// strict, a signer refuses. Each signer closes the block in all cases.
    pub fn block(
        &mut self,
        meter: &mut Meter,
        approvers: u64,
        ctx: &[u8],
        msg: &[u8],
    ) -> Result<Option<Vec<u8>>, Fail> {
        let (b, block) = match self.stock.waiting.pop_front() {
            Some((b, block)) => (b, Ok(block)),
            None if self.next == self.layout.blocks => return Err(Fail::Exhausted),
            None => {
                self.next += 1;
                (self.next - 1, self.commit(meter, true, self.next - 1))
            }
        };
        let out = block.and_then(|block| self.steps(meter, b, block, (approvers, ctx, msg)));
        self.pools.iter_mut().for_each(|p| p.close(b));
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
        let before: Vec<_> = self.pools.iter().map(|p| if first { p.stored() } else { 0 }).collect();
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
        let (c, set, pools, seeds, stock) =
            (&self.coordinator, &self.all, &mut self.pools, self.seeds, &self.stock);
        let count = (self.number << 16) + b as u64;
        stock.open(meter, at_turn);
        let step = |i, p: &mut Pool, m: &[u8]| stock.keep(i, || p.commit(m, &seeds.get("commit", i, count)));
        let sent = replies("commit", meter.round(set, pools, To::All(&c.commit(b)), step))?;
        let block = meter.coordinator(|| c.committed(b, &sent))?;
        if self.ahead {
            let done = meter.local(set, pools, |i, p| stock.keep(i, || p.ahead(b).map(|()| Vec::new())));
            done.into_iter().collect::<Result<Vec<_>, Abort>>()?;
        }
        Ok(block)
    }

    fn steps(
        &mut self,
        meter: &mut Meter,
        b: usize,
        block: Committed,
        (approvers, ctx, msg): (u64, &[u8], &[u8]),
    ) -> Result<Option<Vec<u8>>, Fail> {
        let (c, set, pools, seeds) = (&self.coordinator, &self.all, &mut self.pools, self.seeds);
        let count = (self.number << 16) + b as u64;
        meter.begin(Phase::Online);
        let (mut s, each) = meter.coordinator(|| c.reveal(block, approvers, ctx, msg))?;
        let g = &self.group;
        let step = |i: usize, p: &mut Pool, m: &[u8]| {
            if (approvers >> i) & 1 == 1 { p.approve(m, &approval(g, set, i, ctx, msg)) } else { p.help(m) }
        };
        let sent = replies("reveal", meter.round(set, pools, To::Each(&each), step))?;
        let request = meter.coordinator(|| c.revealed(&mut s, &sent))?;
        let step = |i, p: &mut Pool, m: &[u8]| p.score(m, &seeds.get("score", i, count));
        let sent = replies("score", meter.round(set, pools, To::All(&request), step))?;
        // An attempt counts as passed if the coordinator can call it: its sum lies in the window, and it has a pick.
        let (mut from, mut passed) = (0, 0);
        while let Some((k, _)) = c.scored(&mut s, &sent, from)? {
            (from, passed) = (k + 1, passed + 1);
        }
        meter.attempts(self.layout.attempts as u64, passed);
        let Some((_, request)) = meter.coordinator(|| c.scored(&mut s, &sent, 0))? else { return Ok(None) };
        self.calls += 1;
        let step = |i, p: &mut Pool, m: &[u8]| p.prove(m, &seeds.get("prove", i, count));
        let sent = replies("prove", meter.round(set, pools, To::All(&request), step))?;
        let each = meter.coordinator(|| c.proved(&mut s, &sent))?;
        let sent = replies("answer", meter.round(set, pools, To::Each(&each), |_, p, m| p.answer(m)))?;
        Ok(meter.coordinator(|| c.answered(s, &sent))?)
    }

    /// Runs blocks until one gives a signature, which the stock verifiers check.
    pub fn sign(
        &mut self,
        meter: &mut Meter,
        approvers: u64,
        ctx: &[u8],
        msg: &[u8],
    ) -> Result<Vec<u8>, Fail> {
        self.fill(meter)?;
        loop {
            if let Some(sig) = self.block(meter, approvers, ctx, msg)? {
                meter.signed_stock(&self.group.public.pk, ctx, msg, &sig);
                return Ok(sig);
            }
        }
    }
}
