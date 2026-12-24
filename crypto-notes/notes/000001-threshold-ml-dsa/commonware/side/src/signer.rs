//! What the node needs of the signers: calls from bytes to bytes, with no input or output.

use crate::card::Card;
use crate::ext::{Done, Mark, Sealed, Work};
use chain_core::{Digest, committee::Committee};
use zeroize::Zeroizing;

/// A seed for one call that draws randomness.
pub type Seed = [u8; 64];

/// The source of fresh randomness for one call of the node. Each `&mut` to a generator is one. Outside the
/// twin that feature `mocks` adds for tests, nothing else is, so that the node cannot copy its coins.
pub trait Coins: Sealed {
    /// A fresh seed.
    fn seed(&mut self) -> Zeroizing<Seed>;
    /// A fresh number.
    fn serial(&mut self) -> u64;
}

/// A seed that lasts. It stays at one place on the heap, so that a move of its owner leaves no copy.
pub type Lasting = Box<Zeroizing<Seed>>;

pub(crate) fn lasting(seed: &Seed) -> Lasting {
    let mut out = Box::new(Zeroizing::new([0; 64]));
    out.copy_from_slice(seed);
    out
}

/// Whether these bytes of the process's own memory hold the seed.
#[cfg(test)]
pub(crate) fn lies_in<T>(at: *const T, count: usize, seed: &Seed) -> bool {
    use std::os::unix::fs::FileExt;
    let mut bytes = vec![0; count * size_of::<T>()];
    std::fs::File::open("/proc/self/mem").unwrap().read_exact_at(&mut bytes, at as u64).unwrap();
    bytes.windows(64).any(|window| window == seed)
}

/// The vote key of this node in one term, and the vote keys of the others.
pub trait Voter: Send + 'static {
    /// The committee of the term.
    fn committee(&self) -> &Committee;
    /// The domain of the term.
    fn domain(&self) -> &Digest;
    /// The node's own index, if it is a member with its key.
    fn me(&self) -> Option<usize>;
    /// The node's signature on `body`, unless the key is erased.
    fn sign(&self, body: &[u8]) -> Option<Vec<u8>>;
    /// Whether `signature` is member `index`'s on `body`.
    fn verify(&self, index: usize, body: &[u8], signature: &[u8]) -> bool;
    /// The mark that signing has met a fault in this process, under any key.
    fn mark(&self) -> Mark;
}

/// What a request to a member is for. The node approves it or not before the run sees it.
pub enum Ask {
    /// Fix the signers and the terms of the key.
    Open {
        /// The signers in ascending order.
        signers: Vec<usize>,
        /// The terms.
        terms: Vec<u8>,
    },
    /// Form the key.
    Finish,
    /// Bind the nonce to `message`. This step needs the approval of the message.
    Reveal {
        /// The message, signed under the empty context string.
        message: Vec<u8>,
    },
    /// Respond to the challenge.
    Answer,
}

/// What the coordinator of a key does after a round.
pub enum Step {
    /// It sends this request to each signer.
    Send(Vec<u8>),
    /// The key is formed, and waits for a message.
    Ready,
    /// The signature on the message.
    Signed(Vec<u8>),
    /// The attempt gave no signature and nobody is to blame. The key waits for a message.
    Missed,
    /// These signers sent false replies, and the key has ended.
    Blamed(Vec<usize>),
}

/// A signer of short-lived keys: a set of members makes a key, and all of them sign each message in
/// rounds through a coordinator. A member's state lives in memory alone.
pub trait Short: Send + Sized + 'static {
    /// What is the same for all terms.
    type Setup: Send + 'static;
    /// One member's state for one key.
    type Run: Send;
    /// The coordinator's state for one key. It holds no secret.
    type Lead: Send;

    /// The signer for sets of `signers` members of `committee`.
    fn new(setup: &Self::Setup, committee: &Committee, domain: &Digest, signers: usize) -> Option<Self>;
    /// The body that each signer of `card` signs with its vote key.
    fn vouch(&self, card: &Card) -> Vec<u8>;
    /// A new run of member `me`, and its commitment to a share. It names no other signer.
    fn offer(&self, me: usize, seed: &Seed) -> (Self::Run, Vec<u8>);
    /// What `request` is for.
    fn ask(&self, request: &[u8]) -> Option<Ask>;
    /// The reply of `run`, or none if it refuses.
    fn serve(&self, run: &mut Self::Run, request: &[u8], seed: &Seed) -> Option<Vec<u8>>;
    /// The public key, once the run has formed it.
    fn key(&self, run: &Self::Run) -> Option<Vec<u8>>;
    /// Whether `opening` is the reply of the signer at `place` to the Reveal that `run` has served. It
    /// changes nothing.
    fn accepts(&self, run: &Self::Run, place: usize, opening: &[u8]) -> bool;
    /// The request of Answer, from the replies of all signers to a Reveal.
    fn answer(&self, openings: &[Vec<u8>]) -> Vec<u8>;
    /// The coordinator's state and first request, or the signers whose offers are malformed.
    fn lead(
        &self,
        signers: &[usize],
        terms: &[u8],
        offers: &[Vec<u8>],
        seed: &Seed,
    ) -> Result<(Self::Lead, Vec<u8>), Vec<usize>>;
    /// The next step on the replies of all signers, in their order.
    fn step(&self, lead: &mut Self::Lead, replies: &[Vec<u8>]) -> Step;
    /// The public key, once the coordinator has formed it.
    fn public(&self, lead: &Self::Lead) -> Option<Vec<u8>>;
    /// The request that starts an attempt on `message`, or none if the key is spent.
    fn sign(&self, lead: &mut Self::Lead, message: &[u8], seed: &Seed) -> Option<Vec<u8>>;
}

/// What a session of the root does. The node approves it before the root's part sees a request.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Job {
    /// Sign this message under the empty context string.
    Sign(Vec<u8>),
    /// Move the key to the members of the running term.
    Move {
        /// The number of the move.
        order: u64,
        /// What each member has enrolled, or nothing where the chain lists the keys.
        keys: Vec<Vec<u8>>,
    },
    /// Show that the members of the running term hold the key.
    Prove,
}

/// The number of the move that is called as `order` in the term opened at height `opened`, where the
/// first call of that height's window is `base`. It rises with the terms, so no two terms share one.
pub fn number(opened: u64, base: u64, order: u64) -> Option<u64> {
    if opened >= 1 << 40 {
        return None;
    }
    (opened << 16).checked_add(order.checked_sub(base)?)
}

impl Job {
    /// The move on listed keys under the [`number`] of this call.
    pub fn listed(opened: u64, base: u64, order: u64) -> Option<Self> {
        let order = number(opened, base, order)?;
        if order >> 16 == opened { Some(Self::Move { order, keys: Vec::new() }) } else { None }
    }
}

/// What the key needs in the running term, as one part sees it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Upkeep {
    /// The key has not yet moved to the members of this term.
    Move,
    /// They hold it, and have not shown it.
    Prove,
}

/// What the coordinator of the root does after a reply or a wait.
pub enum Progress {
    /// It sends each request to its peer.
    Send(Vec<(usize, Vec<u8>)>),
    /// It waits for more replies.
    Wait,
    /// It replays a failed run, off the node's thread. The result goes to [`Root::found`].
    Replay(Work),
    /// The signature on the message.
    Signed(Vec<u8>),
    /// The session has ended, with a notice for all peers or none.
    Done(Option<Vec<u8>>),
    /// The session has failed.
    Failed,
}

/// What a part says after a notice.
pub enum Said {
    /// An answer to the sender.
    Back(Vec<u8>),
    /// A notice for all peers.
    All(Vec<u8>),
}

/// One validator's part of a threshold signer with a lasting key.
///
/// Peers are numbered: first the members of the running term, then the holders of the key who are no
/// members, in the order of [`Root::others`].
pub trait Root: Send + 'static {
    /// The public key.
    fn public(&self) -> Vec<u8>;
    /// A term opens, at the turn with this digest, or at launch if it is the `first`. Members and this
    /// node are named by the digests of their identities.
    fn enter(&mut self, first: bool, domain: &Digest, members: &[Digest], me: &Digest);
    /// The encapsulation keys that the chain lists for the members of the term with this domain, which
    /// opens at height `opened`, and the seed of this node's key.
    fn listed(&mut self, _domain: &Digest, _opened: u64, _keys: &[Vec<u8>], _own: Option<&Seed>) {}
    /// Whether the key moves to listed keys, with no enrolment.
    fn lists(&self) -> bool {
        false
    }
    /// On listed keys: the runs of moves in a window, which each faulty holder and member can void once.
    fn tries(&self) -> u32 {
        0
    }
    /// Requests to peers for a share that the part lacks, by their identities.
    fn ask(&mut self, _seed: &Seed) -> Vec<(Digest, Vec<u8>)> {
        Vec::new()
    }
    /// Takes such a request or its answer in this window, and gives what goes back.
    fn mend(&mut self, _from: &Digest, _body: &[u8], _window: u64, _seed: &Seed) -> Option<Vec<u8>> {
        None
    }
    /// The holders of the key who are no members of the running term.
    fn others(&self) -> Vec<Digest>;
    /// Whether the part knows who holds the key.
    fn knows(&self) -> bool {
        true
    }
    /// What the key needs, if anything.
    fn upkeep(&self) -> Option<Upkeep>;
    /// What this member signs with its vote key to take part in the move `order`, if it will. It then erases
    /// the state of the session that it serves.
    fn enrol(&mut self, order: u64, seed: &Seed) -> Option<Vec<u8>>;
    /// A short notice for all peers of what this part knows on who holds the key.
    fn greeting(&self) -> Vec<u8>;
    /// Takes a notice from anyone. What changes the state authenticates itself.
    fn notice(&mut self, from: &Digest, notice: &[u8]) -> Option<Said>;
    /// Whether this node must stay, since it holds a share that may be needed or a record to hand on.
    fn holds(&self) -> bool;
    /// As coordinator: starts a session, without the peers `barred`. It ends the session before.
    fn start(&mut self, job: &Job, barred: &[usize], seed: &Seed) -> Progress;
    /// As coordinator: takes a reply.
    fn take(&mut self, from: usize, reply: &[u8], seed: &Seed) -> Progress;
    /// As coordinator: a round has lasted too long.
    fn late(&mut self, seed: &Seed) -> Progress;
    /// As coordinator: the result of a replay.
    fn found(&mut self, _done: Done, _seed: &Seed) -> Progress {
        Progress::Failed
    }
    /// As a party: no request came for a long time, so all state of sessions is erased.
    fn rest(&mut self);
    /// Whether `request` starts a run, of which a party serves few in a window.
    fn opens(&self, request: &[u8]) -> bool;
    /// As a party: the reply to a request of `coordinator` in a job that the node has approved.
    fn serve(&mut self, coordinator: usize, request: &[u8], job: &Job, seed: &Seed) -> Option<Vec<u8>>;
}

/// The root of a chain that has none.
pub enum NoRoot {}

impl Root for NoRoot {
    fn public(&self) -> Vec<u8> {
        match *self {}
    }
    fn enter(&mut self, _: bool, _: &Digest, _: &[Digest], _: &Digest) {}
    fn others(&self) -> Vec<Digest> {
        match *self {}
    }
    fn upkeep(&self) -> Option<Upkeep> {
        match *self {}
    }
    fn enrol(&mut self, _: u64, _: &Seed) -> Option<Vec<u8>> {
        match *self {}
    }
    fn greeting(&self) -> Vec<u8> {
        match *self {}
    }
    fn notice(&mut self, _: &Digest, _: &[u8]) -> Option<Said> {
        match *self {}
    }
    fn rest(&mut self) {}
    fn opens(&self, _: &[u8]) -> bool {
        match *self {}
    }
    fn holds(&self) -> bool {
        match *self {}
    }
    fn start(&mut self, _: &Job, _: &[usize], _: &Seed) -> Progress {
        match *self {}
    }
    fn take(&mut self, _: usize, _: &[u8], _: &Seed) -> Progress {
        match *self {}
    }
    fn late(&mut self, _: &Seed) -> Progress {
        match *self {}
    }
    fn serve(&mut self, _: usize, _: &[u8], _: &Job, _: &Seed) -> Option<Vec<u8>> {
        match *self {}
    }
}
