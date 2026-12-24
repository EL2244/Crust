//! Boards and a small engine for the plays on the own-key timelock. Boards, fields, sealing and opening are the calls
//! of the crate. The crate leaves the engine to its caller, so one stands here, with signed votes, tests of ancestry
//! and the rules on entry and votes that the specification's section 3 asks. Blocks are labels, a timer fires only
//! where a play calls it, an epoch has no end, and the salt is zero.
#![allow(dead_code)]
use harness::seed::fixed;
use harness::stock::{self, Signer};
use mldsa::Set::MlDsa65;
use own_key_timelock::Vote::{Finalize, Notarize, Nullify};
use own_key_timelock::*;
use std::collections::{BTreeMap, BTreeSet};

pub const EPOCH: u64 = 2;
pub const VIEWS: [u64; 3] = [2, 5, 9];
pub const CUT: Cutoffs = Cutoffs { plan: 1, digests: 2, salt: 2, keys: 3 };
pub const M: [u8; 32] = *b"a message of exactly 32 bytes...";
pub type Fields = Vec<Option<[u8; 32]>>;

pub fn faults(n: usize) -> usize {
    (n - 1) / 3
}

pub fn upto(n: usize) -> Vec<usize> {
    (0..n).collect()
}

pub fn signer(seed: &[u8; 32]) -> Signer {
    Signer::from_seed(stock::Set::MlDsa65, seed)
}

/// The chain's identifier, the domain of votes, the planned views, and the seeds of vote keys and the roots.
#[derive(Clone)]
pub struct Committee {
    pub id: u8,
    pub domain: u8,
    pub views: Vec<u64>,
    pub votes: Vec<[u8; 32]>,
    pub roots: Vec<[u8; 32]>,
}

impl Committee {
    pub fn new(n: usize) -> Committee {
        let each = |label| (0..n as u64).map(|j| fixed(label, j)).collect();
        Committee { id: 1, domain: 1, views: VIEWS.to_vec(), votes: each("vote"), roots: each("root") }
    }

    pub fn keys(&self) -> Vec<Vec<u8>> {
        self.votes.iter().map(|seed| signer(seed).public_key()).collect()
    }

    /// The first stage of a board, under the zero salt.
    pub fn start(&self, rule: Rule) -> Digests {
        Digests::new(&[self.id; 32], EPOCH, rule, MlDsa65, &self.keys(), &self.views, CUT, b"").unwrap()
    }

    /// The items of a batch and the signature of party j.
    pub fn post(&self, j: usize, batch: Batch) -> (Vec<u8>, Vec<u8>) {
        let signature = signer(&self.votes[j]).sign(BATCH_CONTEXT, &batch.message);
        (batch.items, signature)
    }

    /// The second stage, after all parties have posted digests behind any earlier posts.
    pub fn digests(&self, mut first: Digests) -> Keys {
        for (j, root) in self.roots.iter().enumerate() {
            let post = self.post(j, first.batch(j, root).unwrap());
            first.take(j, Place { height: 2, index: 1 + j as u64 }, &post.0, &post.1);
        }
        first.close(b"")
    }

    /// The board after these parties have posted keys.
    pub fn close(&self, mut second: Keys, keyed: &[usize]) -> Board {
        for &j in keyed {
            let post = self.post(j, second.batch(j, &self.roots[j]).unwrap());
            assert!(second.take(j, Place { height: 3, index: j as u64 }, &post.0, &post.1));
        }
        second.close()
    }

    /// The board of a chain that holds all batches of digests, and the batches of keys of these parties.
    pub fn board(&self, rule: Rule, keyed: &[usize]) -> Board {
        self.close(self.digests(self.start(rule)), keyed)
    }

    /// The roots of these parties.
    pub fn held(&self, parties: impl IntoIterator<Item = usize>) -> Vec<(usize, [u8; 32])> {
        parties.into_iter().map(|j| (j, self.roots[j])).collect()
    }

    /// An honest process for each party, in view 1.
    pub fn nodes(&self) -> Vec<Node> {
        let node = |j| Node { j, vote: self.votes[j], root: self.roots[j], view: 1, ..Node::default() };
        (0..self.votes.len()).map(node).collect()
    }

    /// The votes of an epoch, with the fields of a board if it has one.
    pub fn chain<'a>(&self, board: Option<&'a Board>) -> Chain<'a> {
        Chain { domain: self.domain, keys: self.keys(), board }
    }
}

pub fn sealed(board: &Board, view: u64, message: &[u8; 32], fresh: &[u8; 64]) -> Vec<u8> {
    board.table(EPOCH, view).unwrap().seal(b"label", message, fresh, 0).unwrap()
}

/// The verdict of a plain reader.
pub fn verdict(board: &Board, view: u64, given: &Fields, bytes: &[u8]) -> Verdict {
    board.open(EPOCH, view, b"label", given, bytes, Reading::Plain).unwrap()
}

/// The judge: a message that an honest sender seals to the view opens to these fields.
pub fn opens(board: &Board, view: u64, given: &Fields) -> bool {
    verdict(board, view, given, &sealed(board, view, &M, &fixed("seal", view))) == Verdict::Accept(M)
}

/// The releases of a view that these roots give. For honest parties they stand for votes that have left.
pub fn released(board: &Board, n: usize, view: u64, held: &[(usize, [u8; 32])]) -> Fields {
    let mut given = vec![None; n];
    held.iter().for_each(|(j, root)| given[*j] = board.field(*j, root, Finalize, EPOCH, view));
    given
}

/// Adds the fields of votes that carry the release of a view.
pub fn keep(board: &Board, view: u64, given: &mut Fields, votes: &[Ballot]) {
    let carries = |v: &&Ballot| board.carried(v.on.0, v.on.1) == Some(view);
    votes.iter().filter(carries).for_each(|v| given[v.j] = Some(v.field));
}

/// A block: a number, and the view of its parent.
pub type Block = (u8, u64);
/// What a vote signs: kind, view and block.
pub type On = (Vote, u64, Block);

/// A vote with its field, which the signature does not cover.
#[derive(Clone)]
pub struct Ballot {
    pub j: usize,
    pub on: On,
    signature: Vec<u8>,
    pub field: [u8; 32],
}

pub struct Chain<'a> {
    domain: u8,
    keys: Vec<Vec<u8>>,
    board: Option<&'a Board>,
}

impl Chain<'_> {
    fn string(&self, j: usize, (kind, view, block): On) -> Vec<u8> {
        let numbers = [EPOCH, view, block.1].map(u64::to_le_bytes);
        [&[self.domain, j as u8, kind as u8, block.0][..], numbers.as_flattened()].concat()
    }

    /// Whether the signature and the field pass.
    fn valid(&self, v: &Ballot) -> bool {
        mldsa::verify(MlDsa65, &self.keys[v.j], b"vote", &self.string(v.j, v.on), &v.signature)
            && self.board.is_none_or(|b| b.check(v.j, v.on.0, EPOCH, v.on.1, &v.field))
    }

    /// What N - f distinct parties validly voted for.
    pub fn certified(&self, votes: &[Ballot]) -> Option<On> {
        let (n, on) = (self.keys.len(), votes.first()?.on);
        let signers: BTreeSet<_> = votes.iter().map(|v| v.j).collect();
        (signers.len() >= n - faults(n) && votes.iter().all(|v| v.on == on && self.valid(v))).then_some(on)
    }

    /// Leaders take turns from the last party down.
    pub fn leader(&self, view: u64) -> usize {
        let n = self.keys.len();
        (n - view as usize % n) % n
    }
}

/// An honest process. A copy of it is a clone.
#[derive(Clone, Default)]
pub struct Node {
    pub j: usize,
    vote: [u8; 32],
    pub root: [u8; 32],
    pub view: u64,
    /// Whether a leader also runs the next view, on a block that has only the own vote. Rule B bars this.
    pub early: bool,
    journal: BTreeMap<(u8, u64), Block>,
    notarized: BTreeSet<u64>,
    nullified: BTreeSet<u64>,
    /// The last final block, after its view.
    pub last: Option<(u64, Block)>,
}

impl Node {
    /// A vote with no test but that of the own field. A corrupt party casts any.
    pub fn sign(&self, chain: &Chain, on: On) -> Option<Ballot> {
        let field = chain.board.map_or(Some([0; 32]), |b| b.field(self.j, &self.root, on.0, EPOCH, on.1))?;
        Some(Ballot {
            j: self.j,
            on,
            signature: signer(&self.vote).sign(b"vote", &chain.string(self.j, on)),
            field,
        })
    }

    fn cast(&mut self, chain: &Chain, on: On) -> Option<Ballot> {
        let vote = self.sign(chain, on)?;
        (*self.journal.entry((on.0 as u8, on.1)).or_insert(on.2) == on.2).then_some(vote)
    }

    fn voted(&self, kind: Vote, view: u64) -> bool {
        self.journal.contains_key(&(kind as u8, view))
    }

    pub fn timeout(&mut self, chain: &Chain) -> Option<Ballot> {
        self.cast(chain, (Nullify, self.view, (0, 0)))
    }

    /// The proposal of an honest leader, on the highest notarized block that it knows.
    pub fn lead(&mut self, chain: &Chain, block: u8) -> Option<Ballot> {
        self.cast(chain, (Notarize, self.view, (block, self.notarized.last().copied().unwrap_or(0))))
    }

    /// A leader's notarize vote is its proposal. The view was entered, the parent is notarized and not below the last
    /// final block, and each view between is nullified.
    pub fn proposed(&mut self, chain: &Chain, by: &Ballot) -> Option<Ballot> {
        let (kind, view, (_, parent)) = by.on;
        let early = self.early && (parent, view) == (self.view, parent + 1) && self.voted(Notarize, parent);
        let known =
            (parent == 0 || self.notarized.contains(&parent)) && self.last.is_none_or(|x| x.0 <= parent);
        let below = view <= self.view && known && (parent + 1..view).all(|u| self.nullified.contains(&u));
        let leader = by.j == chain.leader(view - early as u64) && kind == Notarize && chain.valid(by);
        if leader && (early || below) && !self.voted(Nullify, view) { self.cast(chain, by.on) } else { None }
    }

    /// Takes a certificate, enters the view after it, and gives the finalize vote if one is due.
    pub fn take(&mut self, chain: &Chain, votes: &[Ballot]) -> Option<Ballot> {
        let (kind, view, block) = chain.certified(votes)?;
        if kind == Nullify { &mut self.nullified } else { &mut self.notarized }.insert(view);
        if kind == Finalize {
            self.last = self.last.max(Some((view, block)));
        }
        self.view = self.view.max(view + 1);
        if kind == Notarize && !self.voted(Nullify, view) {
            self.cast(chain, (Finalize, view, block))
        } else {
            None
        }
    }
}

/// The votes of corrupt parties.
pub fn signed_by(corrupt: &[Node], chain: &Chain, on: On) -> Vec<Ballot> {
    corrupt.iter().filter_map(|c| c.sign(chain, on)).collect()
}

/// The processes time out, the corrupt parties join them in this view, and all get the votes. It gives the votes.
pub fn skip(chain: &Chain, nodes: &mut [Node], corrupt: &[Node], view: u64) -> Vec<Ballot> {
    let mut votes: Vec<_> = nodes.iter_mut().filter_map(|x| x.timeout(chain)).collect();
    votes.extend(signed_by(corrupt, chain, (Nullify, view, (0, 0))));
    nodes.iter_mut().for_each(|x| drop(x.take(chain, &votes)));
    votes
}

/// A leader's block goes to the processes, and then the notarization and the finalization if they form. It gives the
/// finalize votes.
pub fn propose(chain: &Chain, nodes: &mut [Node], corrupt: &[Node], proposal: &Ballot) -> Vec<Ballot> {
    let (_, view, block) = proposal.on;
    let mut votes = signed_by(corrupt, chain, proposal.on);
    votes.extend(nodes.iter_mut().filter_map(|x| x.proposed(chain, proposal)));
    let mut finals = signed_by(corrupt, chain, (Finalize, view, block));
    finals.extend(nodes.iter_mut().filter_map(|x| x.take(chain, &votes)));
    nodes.iter_mut().for_each(|x| drop(x.take(chain, &finals)));
    finals
}
