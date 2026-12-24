//! What a party holds in memory, with its marks. An item that is spent is erased, and one that is not held counts as
//! spent.
use crate::items::Attempt;
use crate::items::Kit;
use crate::items::Name;
use crate::items::Source;
use seed_engine::hash::Digest;

/// The mark of a held attempt or kit.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Mark {
    /// The run has passed, and the commitment is not taken yet.
    Sent,
    /// A list may name it.
    Free,
    /// An open list names it.
    Listed,
    /// Its Mask was sent.
    Masked,
}

/// An attempt, with the commitment and d_a once they are taken.
pub struct Ready {
    pub data: Attempt,
    pub w: Vec<u16>,
    pub d: Digest,
    pub mark: Mark,
}

/// The items of one batch.
pub struct Held {
    pub digest: Digest,
    pub source: Source,
    pub attempts: Vec<Option<Box<Ready>>>,
    pub kits: Vec<Option<Box<(Kit, Mark)>>>,
    /// Whether each coin is free.
    pub coins: Vec<bool>,
    /// Whether its attempts are still to come.
    pub waits: bool,
}

/// All batches.
#[derive(Default)]
pub struct Stock(pub Vec<Held>);

/// Whether a digest begins with these bytes.
pub fn begins(digest: &Digest, first: &[u8]) -> bool {
    digest[..first.len()] == *first
}

/// Whether an item is held under this mark.
pub fn marked(held: Option<Mark>, mark: Mark) -> bool {
    match held {
        Some(x) => x == mark,
        None => false,
    }
}

fn remark_attempt(place: &mut Option<Box<Ready>>, mark: Mark) {
    if let Some(x) = place {
        x.mark = mark;
    }
}

fn remark_kit(place: &mut Option<Box<(Kit, Mark)>>, mark: Mark) {
    if let Some(x) = place {
        x.1 = mark;
    }
}

/// Whether the attempt waits for its commitment.
fn sent(place: &Option<Box<Ready>>) -> bool {
    match place {
        Some(x) => x.mark == Mark::Sent,
        None => false,
    }
}

impl Held {
    fn mark_attempt(&mut self, index: usize, mark: Option<Mark>) {
        if index < self.attempts.len() {
            match mark {
                Some(mark) => remark_attempt(&mut self.attempts[index], mark),
                None => self.attempts[index] = None,
            }
        }
    }

    fn mark_kit(&mut self, index: usize, mark: Option<Mark>) {
        if index < self.kits.len() {
            match mark {
                Some(mark) => remark_kit(&mut self.kits[index], mark),
                None => self.kits[index] = None,
            }
        }
    }

    fn spend_coin(&mut self, index: usize) {
        if index < self.coins.len() {
            self.coins[index] = false;
        }
    }

    /// Spends the attempts with no commitment.
    pub fn spend_sent(&mut self) {
        for a in 0..self.attempts.len() {
            if sent(&self.attempts[a]) {
                self.attempts[a] = None;
            }
        }
    }
}

impl Stock {
    /// The first batch whose last digest begins with these bytes.
    pub fn batch(&self, first: &[u8]) -> Option<usize> {
        let mut out = None;
        for b in 0..self.0.len() {
            if out.is_none() && begins(&self.0[b].digest, first) {
                out = Some(b);
            }
        }
        out
    }

    /// An attempt with its batch.
    pub fn attempt(&self, name: &Name) -> Option<(&Ready, &Held)> {
        let held = &self.0[self.batch(&name.batch)?];
        match held.attempts.get(name.index) {
            Some(Some(x)) => Some((x, held)),
            _ => None,
        }
    }

    /// A kit with its mark and its batch.
    pub fn kit(&self, name: &Name) -> Option<(&(Kit, Mark), &Held)> {
        let held = &self.0[self.batch(&name.batch)?];
        match held.kits.get(name.index) {
            Some(Some(x)) => Some((x, held)),
            _ => None,
        }
    }

    /// The mark of a held kit.
    pub fn kit_mark(&self, name: &Name) -> Option<Mark> {
        Some(self.kit(name)?.0.1)
    }

    /// Marks an attempt, or spends it.
    pub fn mark_attempt(&mut self, name: &Name, mark: Option<Mark>) {
        if let Some(b) = self.batch(&name.batch) {
            self.0[b].mark_attempt(name.index, mark);
        }
    }

    /// Marks a kit, or spends it.
    pub fn mark_kit(&mut self, name: &Name, mark: Option<Mark>) {
        if let Some(b) = self.batch(&name.batch) {
            self.0[b].mark_kit(name.index, mark);
        }
    }

    /// Spends an attempt (kind 0), a kit (1), a coin (2) or all items (3) of batch number b.
    pub fn spend(&mut self, b: usize, kind: u8, index: usize) {
        match kind {
            0 => self.0[b].mark_attempt(index, None),
            1 => self.0[b].mark_kit(index, None),
            2 => self.0[b].spend_coin(index),
            _ => drop(self.0.remove(b)),
        }
    }

    /// The held attempts, kits and coins of a batch.
    pub fn count(&self, b: usize) -> [usize; 3] {
        let (held, mut out) = (&self.0[b], [0; 3]);
        for i in 0..held.attempts.len() {
            out[0] += held.attempts[i].is_some() as usize;
        }
        for i in 0..held.kits.len() {
            out[1] += held.kits[i].is_some() as usize;
        }
        for i in 0..held.coins.len() {
            out[2] += held.coins[i] as usize;
        }
        out
    }

    /// Drops the batches that hold nothing and wait for nothing.
    pub fn sweep(&mut self) {
        let mut b = 0;
        while b < self.0.len() {
            if self.count(b) == [0; 3] && !self.0[b].waits {
                self.0.remove(b);
            } else {
                b += 1;
            }
        }
    }
}
