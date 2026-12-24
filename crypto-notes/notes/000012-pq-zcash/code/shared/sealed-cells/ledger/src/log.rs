//! The host's log of approvals (A.7).
use crate::{chain::Chain, rules::*};
use base::Dg;

#[derive(Clone, Debug)]
pub struct Entry {
    pub id: Dg, pub txid: Dg, pub inputs: Vec<Dg>, pub x: u64, pub branch: u32,
    pub pays: bool, pub sent: bool, pub shared: bool,
}
impl Entry {
    /// The lesser of x and the last height of its branch.
    pub fn last(&self, c: &Chain) -> u64 { self.x.min(c.rules.last(self.branch)) }
    pub fn height(&self) -> u64 { self.x.saturating_sub(WINDOW as u64) }
    pub fn meets(&self, s: &[Dg]) -> bool { self.inputs.iter().any(|i| s.contains(i)) }
    /// The chain spends one of its inputs at or below this height.
    pub fn spent(&self, c: &Chain, by: u64) -> bool { self.inputs.iter().any(|i| c.spent(i).is_some_and(|s| s.0 <= by)) }
    pub fn locks(&self, c: &Chain) -> bool { self.last(c) >= c.tip() && !self.spent(c, u64::MAX) }
    /// q is the height up to which the pinned block or finality fixes the chain.
    pub fn live(&self, c: &Chain, q: u64) -> bool { self.last(c) > q && !self.spent(c, q) }
}

#[derive(Clone, Default)]
pub struct Log(pub Vec<Entry>);
impl Log {
    pub fn named(&self, id: Option<Dg>) -> impl Iterator<Item = &Entry> { self.0.iter().filter(move |e| Some(e.id) == id) }
    pub fn locked(&self, c: &Chain, key: &Dg, id: Option<Dg>) -> bool {
        base::on("W.lock") && self.0.iter().any(|e| Some(e.id) != id && e.inputs.contains(key) && e.locks(c))
    }
    pub fn mark_sent(&mut self, txid: &Dg) { self.0.iter_mut().filter(|e| e.txid == *txid).for_each(|e| e.sent = true); }
    /// The entries of an id leave together, once all are final.
    pub fn tidy(&mut self, c: &Chain) {
        let keep: Vec<Dg> = self.0.iter().filter(|e| e.last(c) + FINAL > c.tip()).map(|e| e.id).collect();
        self.0.retain(|e| keep.contains(&e.id));
    }
}
