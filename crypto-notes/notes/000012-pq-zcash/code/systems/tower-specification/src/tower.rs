//! The tower back end's Check (Section 20): the list, the table of anchors and the container of the block proof.
use crate::bundle::Stamp;
use crate::net::Net;
use crate::state::State;
use crate::word::*;

/// What a stamp claims, computed from the state before the block.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Claim {
    /// For each group: H_V(X(0)), the V item at the stamp's anchor, and the S item.
    pub groups: Vec<[W; 3]>,
    /// Anchors, oldest first.
    pub table: Vec<W>,
}

impl Claim {
    /// None if the stamp names an anchor that is not held, or not one for each body.
    pub fn new(net: &Net, s: &State, k: &Stamp) -> Option<Claim> {
        if k.anchors.len() != k.bodies.len() {
            return None;
        }
        let mut groups = vec![];
        for (b, len) in k.bodies.iter().zip(&k.anchors) {
            let (anchor, txid) = (s.anchor(*len)?.word, b.head.txid(net));
            for j in 0..b.head.descriptors.len() {
                let digest = b.v_pub(net, anchor, j).digest(net);
                groups.push([digest, net.item(digest, anchor), b.head.s_pub(txid, j).item(net)]);
            }
        }
        let least = *k.anchors.iter().min()?;
        let top = net.ep(*k.anchors.iter().max()?);
        let e = k.bodies.iter().map(|b| b.e).min()?;
        let listed = |len: u64| len <= least && top <= net.ep(len) + 1 && e <= net.ep(len);
        let mut table: Vec<W> = s.anchors.iter().rev().filter(|a| listed(a.len)).take(2 * net.epoch_len() as usize).map(|a| a.word).collect();
        table.reverse();
        Some(Claim { groups, table })
    }

    /// The list that the block proof reads: H_V(X(0)) and the S item of each group.
    pub fn list(&self) -> Vec<W> {
        self.groups.iter().flat_map(|g| [g[0], g[2]]).collect()
    }

    /// The items of bare wallet proofs, V before S.
    pub fn items(&self) -> Vec<W> {
        self.groups.iter().flat_map(|g| [g[1], g[2]]).collect()
    }
}

pub const MAX_PROOF: usize = 1 << 18;

/// The rule for a stamp in a block. `verify` is the block proof's verifier, on the list, the table and salt | proof.
pub fn check(net: &Net, claim: &Claim, evidence: &[u8], verify: impl FnOnce(&[W], &[W], &[u8]) -> bool) -> bool {
    let list = claim.list();
    let distinct = list.iter().copied().collect::<WordSet>().len() == list.len();
    (1..=net.p.cap).contains(&claim.groups.len())
        && !claim.table.is_empty()
        && distinct
        && !list.contains(&ZERO)
        && evidence.first() == Some(&1)
        && (33..33 + MAX_PROOF).contains(&evidence.len())
        && verify(&list, &claim.table, &evidence[1..])
}
