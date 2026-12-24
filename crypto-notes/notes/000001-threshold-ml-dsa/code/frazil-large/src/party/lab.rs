//! Rules left out, and what a cheater reads of its own state.
use super::*;
use seed_engine::k::K;

impl Party {
    /// A party on any profile, with rules of this crate left out. The second number is not read.
    pub fn without(share: Share, keys: Keys, rules: (u64, u64)) -> Result<Party, Abort> {
        let mut out = Party::of(share, keys);
        out.signer.without = rules;
        Ok(out)
    }

    /// Leaves rules out from now on.
    pub fn leave_out(&mut self, rules: (u64, u64)) {
        self.signer.without = rules;
    }

    /// The point of the number on any challenge.
    pub fn point(&self, pick: &moulin_core::pick::Pick, attempt: &Attempt, kit: &Kit) -> [u64; 8] {
        self.signer.number(pick, attempt, kit)
    }

    /// The share and the layer keys.
    pub fn secrets(&self) -> (&Share, &[large_engine::hash::Key]) {
        (&self.signer.share, &self.signer.layer)
    }

    /// The points of the turns of the first load.
    pub fn turns(&self) -> &[u32] {
        &self.signer.loads[0].turns
    }

    /// The own key.
    pub fn own(&self) -> [u8; 32] {
        *self.signer.share.own
    }

    /// A held attempt.
    pub fn attempt(&self, name: &Name) -> Option<&Attempt> {
        self.stock.0[self.stock.batch(&name.batch)?].attempts.get(name.index)?.as_deref()
    }

    /// A held kit.
    pub fn kit(&self, name: &Name) -> Option<&Kit> {
        self.stock.0[self.stock.batch(&name.batch)?].kits.get(name.index)?.as_deref()
    }

    /// Holds what an ideal batch has made, and gives Commit.
    pub fn hold(&mut self, made: Made, fresh: &[u8; 48]) -> Vec<u8> {
        self.used += if made.order.kits { 0 } else { made.order.count as u64 };
        self.commit(made, fresh)
    }

    /// A held coin.
    pub fn coin(&self, name: &Name) -> Option<K> {
        self.stock.0[self.stock.batch(&name.batch)?].coins.get(name.index)?.as_ref().map(|x| ***x)
    }

    /// Whether an attempt, a kit and a coin are held.
    pub fn free(&self, attempt: &Name, kit: &Name, coin: &Name) -> [bool; 3] {
        [self.attempt(attempt).is_some(), self.kit(kit).is_some(), self.coin(coin).is_some()]
    }

    pub(super) fn remember(&mut self, list: Box<List>, position: usize) {
        for x in &list.positions[position + 1..] {
            let at = self.stock.batch(&x.names[0].batch).unwrap();
            self.stock.0[at].attempts[x.names[0].index] = Some(x.attempt.clone());
        }
        self.lists.push(list);
    }

    pub(super) fn keep(&mut self, coin: (usize, usize, &Zeroizing<K>), positions: &[Position]) {
        for x in positions {
            let at = x.names.map(|name| self.stock.batch(&name.batch).unwrap());
            if !self.signer.holds(rule::ATTEMPT_ONCE) {
                self.stock.0[at[0]].attempts[x.names[0].index] = Some(x.attempt.clone());
            }
            if !self.signer.holds(rule::ATTEMPT_ONCE) || !self.signer.holds(rule::COIN_ONCE) {
                self.stock.0[coin.0].coins[coin.1] = Some(Box::new(coin.2.clone()));
            }
            if !self.signer.holds(rule::KIT_ONCE) {
                self.stock.0[at[1]].kits[x.names[1].index] = Some(x.kit.clone());
            }
        }
    }
}
