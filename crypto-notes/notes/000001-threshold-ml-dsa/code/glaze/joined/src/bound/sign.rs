//! The steps of a block in the bound form. Reveal, Score and Prove send gates on their node and their reply under a
//! seal, and Score, Prove and Answer run only on the gates of all others on the node before. A request that fails a
//! test before its gates have passed changes nothing.
use super::pool::Ready;
use super::{Awaited, GATE, Own, PROVE, SCORE};
use crate::keys::{Group, Key, blank};
use crate::sign::{Abort, Approval};
use crate::wire;
use crate::wire::{Digest, HEAD};
use std::sync::Arc;
use zeroize::Zeroizing;

/// Bytes of stack that a call on secrets overwrites when it ends.
const DEPTH: usize = 1 << 18;

/// The step that a block took last, with what the next one tests.
enum Branch {
    Fresh,
    /// The own commitment.
    Committed(Box<Digest>),
    Revealed(Box<Awaited>),
    Scored(Box<Awaited>),
    Proved(Box<Awaited>),
    Spent,
}

/// What the form adds to a pool.
struct Tree {
    own: Box<Own>,
    trunk: Digest,
    sid: Digest,
    place: usize,
    members: usize,
    branches: Vec<Branch>,
}

/// One signer.
pub struct Signer {
    plain: crate::sign::Signer,
    /// In a box, so that an empty place is one word that is set.
    tree: Option<Box<Tree>>,
}

/// A request without its gates.
fn ungated(msg: &[u8]) -> Vec<u8> {
    let mut out = msg[..HEAD].to_vec();
    out.extend_from_slice(&msg[HEAD + GATE..]);
    out
}

impl Signer {
    /// A signer on its key.
    pub fn new(group: Arc<Group>, key: Key) -> Signer {
        Signer { plain: crate::sign::Signer::new(group, key), tree: None }
    }

    /// The signer's key, which the session of each pool reads.
    pub fn key(&self) -> &Key {
        self.plain.key()
    }

    /// The key, once the pool is dropped and wiped.
    pub fn into_key(self) -> Key {
        self.plain.into_key()
    }

    /// Takes a ready pool that was made under this key, in place of the one before, under the tests of the plain form.
    pub fn take(&mut self, ready: Ready) -> Result<(), Abort> {
        ct::wiped!(DEPTH, {
            let key = self.plain.key();
            if !super::gated(key.form) || !ready.own.of(key) {
                return Err(Abort::Key);
            }
            let (blocks, members, sid) = (ready.plain.blocks, ready.plain.set.len(), ready.plain.sid);
            self.plain.accept(ready.plain)?;
            let (mut branches, place) = (Vec::with_capacity(blocks), self.plain.place()?);
            for _ in 0..blocks {
                branches.push(Branch::Fresh);
            }
            let tree = Tree { own: ready.own, trunk: ready.trunk, sid, place, members, branches };
            self.tree = Some(Box::new(tree));
            Ok(())
        })
    }

    /// Spends a block that the caller will not use, and wipes what it holds.
    pub fn retire(&mut self, block: usize) -> Result<(), Abort> {
        ct::wiped!(DEPTH, {
            let tree = self.tree.as_mut().ok_or(Abort::Coordinator)?;
            self.plain.retire(block)?;
            tree.branches[block] = Branch::Spent;
            Ok(())
        })
    }

    /// Commit, with 32 bytes that are not all zero. Request and reply are those of the plain form.
    pub fn commit(&mut self, msg: &[u8], fresh: &[u8; 32]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(DEPTH, {
            let tree = self.tree.as_mut().ok_or(Abort::Coordinator)?;
            if blank(fresh) {
                return Err(Abort::Bytes);
            }
            let b = self.plain.block(msg)?;
            let (mut more, mut coins) = (Zeroizing::new(Vec::with_capacity(36)), Zeroizing::new([0u8; 64]));
            more.extend_from_slice(&(b as u32).to_le_bytes());
            more.extend_from_slice(fresh);
            tree.own.coins(&tree.trunk, &more, &mut coins);
            let out = self.plain.commit_on(msg, &coins[..])?;
            tree.branches[b] = Branch::Committed(Box::new(wire::arrays::<64>(&out[..64])[0]));
            Ok(out)
        })
    }

    /// Reveal, on the approved message. Request: the head, all commitments (64 each) and the root of the sums (64), or
    /// the sums where they are listed. Reply: the gates, and the reply of the plain form under the seal.
    pub fn reveal(&mut self, msg: &[u8], approved: &Approval) -> Result<Vec<u8>, Abort> {
        ct::wiped!(DEPTH, {
            let tree = self.tree.as_mut().ok_or(Abort::Coordinator)?;
            let b = self.plain.block(msg)?;
            let end = HEAD + 64 * tree.members;
            if msg.len() < end {
                return Err(Abort::Malformed);
            }
            let root = super::root(self.plain.group(), &tree.sid, b, &msg[end..]).ok_or(Abort::Malformed)?;
            let cms = wire::arrays::<64>(&msg[HEAD..end]);
            match &tree.branches[b] {
                Branch::Committed(cm) if **cm == cms[tree.place] => {}
                _ => return Err(Abort::Coordinator),
            }
            let bound = wire::bound(&cms, &root);
            let mut plain = msg[..HEAD].to_vec();
            plain.extend_from_slice(&bound);
            let seed = Zeroizing::new(self.plain.reveal_closed(&plain, approved)?);
            let mu = glaze::fips::mu(&self.plain.group().public, approved.message);
            let (out, awaited) = tree.own.sealed(&super::revealed(&tree.trunk, b, &mu, &bound), seed);
            tree.branches[b] = Branch::Revealed(Box::new(awaited));
            Ok(out)
        })
    }

    /// The block of a request, and the node of its last step if this is the step before and the gates hold.
    fn gated(&self, msg: &[u8], step: u8) -> Result<(usize, Digest), Abort> {
        let tree = self.tree.as_ref().ok_or(Abort::Coordinator)?;
        let b = self.plain.block(msg)?;
        if msg.len() < HEAD + GATE {
            return Err(Abort::Malformed);
        }
        let awaited = match &tree.branches[b] {
            Branch::Revealed(a) if step == SCORE => a,
            Branch::Scored(a) if step == PROVE => a,
            Branch::Proved(a) if step > PROVE => a,
            _ => return Err(Abort::Coordinator),
        };
        if !awaited.met(&msg[HEAD..HEAD + GATE]) {
            return Err(Abort::Gates);
        }
        Ok((b, awaited.node))
    }

    /// Score or Prove: the call of the plain form on the coins of its node, and its reply under the seal. If that call
    /// spends the block and refuses, it refuses each later request too.
    fn branch(&mut self, msg: &[u8], step: u8) -> Result<Vec<u8>, Abort> {
        let (b, before) = self.gated(msg, step)?;
        let tree = self.tree.as_mut().ok_or(Abort::Coordinator)?;
        let (plain, mut coins) = (ungated(msg), Zeroizing::new([0u8; 64]));
        let node = super::branch(&before, step, &plain);
        tree.own.coins(&node, &[], &mut coins);
        // All signers have taken the step before on one node, so its reply is public now.
        self.plain.open_sent(msg);
        let reply = if step == SCORE {
            self.plain.score_closed(&plain, &coins[..])?
        } else {
            self.plain.prove_closed(&plain, &coins[..])?
        };
        let (out, awaited) = tree.own.sealed(&node, Zeroizing::new(reply));
        let awaited = Box::new(awaited);
        tree.branches[b] = if step == SCORE { Branch::Scored(awaited) } else { Branch::Proved(awaited) };
        Ok(out)
    }

    /// Score. Request: the head, the sum of the gates of Reveal (32) and the commitment hashes. Reply: the gates, and
    /// the scores under the seal.
    pub fn score(&mut self, msg: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(DEPTH, { self.branch(msg, SCORE) })
    }

    /// Prove. Request: the head, the sum of the gates of Score (32) and the call of the plain form. Reply: the gates,
    /// and the reply of the plain form under the seal.
    pub fn prove(&mut self, msg: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(DEPTH, { self.branch(msg, PROVE) })
    }

    /// Answer. Request: the head, the sum of the gates of Prove (32) and the request of the plain form. Reply: the
    /// masked response.
    pub fn answer(&mut self, msg: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(DEPTH, {
            let (b, _) = self.gated(msg, PROVE + 1)?;
            let tree = self.tree.as_mut().ok_or(Abort::Coordinator)?;
            tree.branches[b] = Branch::Spent;
            self.plain.answer(&ungated(msg))
        })
    }
}

/// For tests alone.
#[cfg(feature = "lab")]
impl Signer {
    /// The signer of the plain form inside.
    pub fn plain(&self) -> &crate::sign::Signer {
        &self.plain
    }
}
