//! The part of the sample host for helpers ahead (section 9 of specs/glaze-helped-ahead.md). One process holds the
//! folder and takes the steps of a pool in turn, and pools and approvals end with it.
use super::{Host, No};
use glaze_helped::Abort;
use glaze_helped::ahead::{Approval, Pool};
use glaze_helped::key::Key;
use std::collections::HashMap;
use std::sync::Arc;

/// The steps after Name. At Reveal the coordinator names context and message, which pick an approval.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Step<'a> {
    Start,
    Engines,
    Toss,
    Echo,
    Ready,
    Commit,
    Score,
    Prove,
    Coin,
    Second,
    Open,
    Answer,
    Reveal(&'a [u8], &'a [u8]),
}

/// A pool, and the last message with its number, step and reply.
struct Open {
    pool: Pool,
    key: Arc<Key>,
    last: (u64, usize, Vec<u8>, Vec<u8>),
}

/// Approvals and pools.
#[derive(Default)]
pub struct State {
    words: Vec<Approval>,
    pools: HashMap<u64, Open>,
}

impl Host {
    /// The application approves a message for holders and signers, with all names from its own record.
    pub fn approve_ahead(&mut self, word: Approval) {
        self.early.words.push(word);
    }

    /// Name. The request picks among the sets that the operator serves. series bounds the series of a pool.
    pub fn open_ahead(&mut self, link: u64, request: &[u8], series: usize) -> Result<(u64, Vec<u8>), No> {
        self.heard(link)?;
        if self.early.pools.len() >= self.limits.pools {
            return Err(No::Duty("too many pools"));
        }
        let (handle, fresh) = self.fresh()?;
        let most = [series, self.limits.most.blocks, self.limits.most.attempts];
        let name = |key: &Arc<Key>| Some((key.clone(), Pool::name(key.clone(), request, most, &fresh).ok()?));
        let (key, (pool, out)) = self.keys.iter().find_map(name).ok_or(No::Step(Abort::Refused))?;
        self.early.pools.insert(handle, Open { pool, key, last: (0, 0, Vec::new(), Vec::new()) });
        Ok((handle, out))
    }

    /// A later step, under the number that the link gives it. The last message gets again the bytes that were sent, and
    /// an older one gets nothing. A failed step of the pool drops it, and a block is closed at a failure and after
    /// Answer. A request that finds no approval leaves its block as it is.
    pub fn step_ahead(&mut self, from: (u64, u64), handle: u64, step: Step, m: &[u8]) -> Result<Vec<u8>, No> {
        use Step::*;
        self.heard(from.0)?;
        let fresh = self.short();
        let open = self.early.pools.get_mut(&handle).ok_or(No::Duty("no such pool"))?;
        let kinds = [Start, Engines, Toss, Echo, Ready, Commit, Score, Prove, Coin, Second, Open, Answer];
        let kind = 1 + kinds.iter().position(|k| *k == step).unwrap_or(kinds.len());
        if (from.1, kind, m) == (open.last.0, open.last.1, &open.last.2[..]) {
            return Ok(open.last.3.clone());
        } else if from.1 <= open.last.0 {
            return Err(No::Duty("an old message"));
        }
        let (p, key) = (&mut open.pool, &open.key);
        let out = match step {
            Start => p.start(m),
            Engines if p.roots_due() => p.roots(m, &fresh),
            Engines => p.engines(m),
            Toss => p.toss(m),
            Echo => p.echo(m),
            Ready => p.ready(m).map(|()| Vec::new()),
            Commit => p.commit(m, &fresh),
            Reveal(ctx, message) => {
                let named = |a: &Approval| {
                    (&a.kid, &a.set[..], &a.signers[..], a.party)
                        == (&key.group().kid, key.set(), key.active(), self.party)
                };
                let fits = |a: &&Approval| {
                    a.did == key.group().did && named(a) && a.ctx == ctx && a.message == message
                };
                let word = self.early.words.iter().find(fits);
                p.approve(m, word.ok_or(No::Duty("no approval for these sets"))?)
            }
            Score => p.score(m, &fresh),
            Prove => p.prove(m),
            Coin => p.coin(m),
            Second => p.second(m),
            Open => p.open(m),
            Answer => p.answer(m),
        };
        if kind > 5 && (out.is_err() || step == Answer) && m.len() >= 2 {
            p.close(m[0] as usize | (m[1] as usize) << 8);
        }
        match &out {
            Ok(reply) => open.last = (from.1, kind, m.to_vec(), reply.clone()),
            Err(_) if kind <= 5 => drop(self.early.pools.remove(&handle)),
            Err(_) => open.last = (from.1, 0, Vec::new(), Vec::new()),
        }
        Ok(out?)
    }

    /// Work on a series before the message, on the operator's word.
    pub fn work_ahead(&mut self, handle: u64, series: usize) -> Result<(), No> {
        Ok(self.early.pools.get_mut(&handle).ok_or(No::Duty("no such pool"))?.pool.ahead(series)?)
    }

    /// At a timeout, or once the link has said so, closes a block, or with no block drops a pool. A helper drops its
    /// deposits in this way once the link has delivered them.
    pub fn expire_ahead(&mut self, handle: u64, block: Option<usize>) {
        if let Some(b) = block {
            self.early.pools.entry(handle).and_modify(|open| open.pool.close(b));
        } else {
            self.early.pools.remove(&handle);
        }
    }
}
