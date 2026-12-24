//! The part of the sample host for dealt masks (section 11 of specs/glaze-helped-dealt.md). All holders sign, so the
//! operator serves one key. Pools end with the process, and so do approvals, which are those of helpers online.
use super::{Host, No, approver};
use glaze_helped::dealt::session::Pool;
use glaze_helped::key::dealt::Key;
use glaze_helped::session::Approval;
use std::collections::HashMap;
use std::sync::Arc;

/// The steps after Name. At Reveal the coordinator names context and message, which pick an approval.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Step<'a> {
    Start,
    Coins,
    Toss,
    Link,
    Ready,
    Commit,
    Score,
    Prove,
    Answer,
    Reveal(&'a [u8], &'a [u8]),
}

/// A pool, and the last message with its number, step and reply.
struct Open {
    pool: Pool,
    last: (u64, usize, Vec<u8>, Vec<u8>),
}

/// The key and its pools.
#[derive(Default)]
pub struct State {
    key: Option<Arc<Key>>,
    pools: HashMap<u64, Open>,
}

impl Host {
    /// The operator serves the key on dealt masks.
    pub fn serve_dealt(&mut self) -> Result<(), No> {
        self.dealt.key = Some(Arc::new(self.store()?.dealt_key()?));
        Ok(())
    }

    /// Name.
    pub fn open_dealt(&mut self, link: u64, request: &[u8]) -> Result<(u64, Vec<u8>), No> {
        self.heard(link)?;
        let key = self.dealt.key.clone().ok_or(No::Duty("no key is served"))?;
        if self.dealt.pools.len() >= self.limits.pools {
            return Err(No::Duty("too many pools"));
        }
        let (handle, fresh) = self.fresh()?;
        let (pool, out) = Pool::name(key, request, self.limits.most, &fresh)?;
        self.dealt.pools.insert(handle, Open { pool, last: (0, 0, Vec::new(), Vec::new()) });
        Ok((handle, out))
    }

    /// A later step, under the number that the link gives it. The last message gets again the bytes that were sent, and
    /// an older one gets nothing. A failed step of the pool drops it, and a failed step of a block closes the block. A
    /// request that finds no approval leaves its block as it is.
    pub fn step_dealt(&mut self, from: (u64, u64), handle: u64, step: Step, m: &[u8]) -> Result<Vec<u8>, No> {
        use Step::*;
        self.heard(from.0)?;
        let (fresh, opening) = (self.short(), self.short());
        let open = self.dealt.pools.get_mut(&handle).ok_or(No::Duty("no such pool"))?;
        let kinds = [Start, Coins, Toss, Link, Ready, Commit, Score, Prove, Answer];
        let kind = 1 + kinds.iter().position(|k| *k == step).unwrap_or(kinds.len());
        if (from.1, kind, m) == (open.last.0, open.last.1, &open.last.2[..]) {
            return Ok(open.last.3.clone());
        } else if from.1 <= open.last.0 {
            return Err(No::Duty("an old message"));
        }
        let p = &mut open.pool;
        let out = match step {
            Start => p.start(m),
            Coins if p.roots_due() => p.roots(m, &fresh, &opening),
            Coins => p.coins(m, &fresh),
            Toss => p.toss(m),
            Link => p.link(m, &fresh),
            Ready => p.ready(m).map(|()| Vec::new()),
            Commit => p.commit(m, &fresh),
            Reveal(ctx, message) if approver(m, self.party) => {
                let g = self.dealt.key.as_ref().ok_or(No::Duty("no key is served"))?.group();
                let all = |a: &Approval| a.set.iter().copied().eq(0..g.d.row.n);
                let named = |a: &Approval| a.kid == g.kid && a.party == self.party && all(a);
                let fits = |a: &&Approval| a.did == g.did && named(a) && a.ctx == ctx && a.message == message;
                let word = self.inside.iter().find(fits);
                p.approve(m, word.ok_or(No::Duty("no approval for this key"))?)
            }
            Reveal(..) => p.help(m),
            Score => p.score(m, &fresh),
            Prove => p.prove(m, &fresh),
            Answer => p.answer(m),
        };
        if kind > 5 && out.is_err() && m.len() >= 2 {
            p.close(m[0] as usize | (m[1] as usize) << 8);
        }
        match &out {
            Ok(reply) => open.last = (from.1, kind, m.to_vec(), reply.clone()),
            Err(_) if kind <= 5 => drop(self.dealt.pools.remove(&handle)),
            Err(_) => open.last = (from.1, 0, Vec::new(), Vec::new()),
        }
        Ok(out?)
    }

    /// Closes a block, or with no block drops a pool, as a timeout does.
    pub fn expire_dealt(&mut self, handle: u64, block: Option<usize>) {
        if let Some(b) = block {
            self.dealt.pools.entry(handle).and_modify(|open| open.pool.close(b));
        } else {
            self.dealt.pools.remove(&handle);
        }
    }

    /// A view for tests.
    pub fn pool_dealt(&self, handle: u64) -> Option<&Pool> {
        self.dealt.pools.get(&handle).map(|open| &open.pool)
    }
}
