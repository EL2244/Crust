//! The committee of one term, and one party's view of it.

use crate::{Backend, List, Signature, VoteKey, VoteSecret, backend::DEPTH};
use bytes::{BufMut, Bytes, BytesMut};
use chain_core::{
    Digest,
    committee::{Committee, Member, quorum},
    hash,
    header::Header,
    list,
    vote::message,
};
use commonware_cryptography::{
    PublicKey,
    certificate::{AssemblyError, Membership},
};
use commonware_parallel::Strategy;
use commonware_utils::{
    Participant,
    ordered::{Map, Set},
};
use core::fmt::{Debug, Formatter, Result as FmtResult};
use std::{
    collections::VecDeque,
    sync::atomic::{AtomicBool, Ordering::SeqCst},
    sync::{Arc, Mutex},
};

/// How many verified signatures a party remembers for each member. An honest member casts at most
/// two votes in a view.
const REMEMBERED: usize = 16;

struct Term<P: PublicKey, B: Backend> {
    participants: Set<P>,
    committee: Committee,
    domain: Digest,
    expanded: Vec<B::Public>,
}

/// The committee of a term with its keys expanded. Clones share the keys.
pub struct Voters<P: PublicKey, B: Backend>(Arc<Term<P, B>>);

impl<P: PublicKey, B: Backend> Voters<P, B> {
    /// The voters of the term with this domain. A member's index is the place of its identity key
    /// in Commonware's order.
    pub fn new(domain: Digest, members: &Map<P, VoteKey>) -> Option<Self> {
        let committee = Committee::new(
            members
                .iter_pairs()
                .map(|(who, key)| Member { id: hash::identity(who.as_ref()), key: *key.bytes() })
                .collect(),
        )?;
        let expanded = members.values().iter().map(|key| B::expand(key.bytes())).collect();
        Some(Self(Arc::new(Term { participants: members.keys().clone(), committee, domain, expanded })))
    }

    /// The voters of the term that `turn` starts, if it names these members.
    pub fn named_by(turn: &Header, members: &Map<P, VoteKey>) -> Option<Self> {
        let voters = Self::new(turn.digest(), members)?;
        (turn.is_turn() && voters.committee().digest() == turn.next).then_some(voters)
    }

    /// The identity keys in order.
    pub fn participants(&self) -> &Set<P> {
        &self.0.participants
    }

    /// The committee as headers name it and clients read it.
    pub fn committee(&self) -> &Committee {
        &self.0.committee
    }

    /// The domain of the term.
    pub fn domain(&self) -> &Digest {
        &self.0.domain
    }

    /// The list of the `count` lowest signers among `signatures`, in `chain-core`'s encoding.
    /// Nothing is verified.
    pub fn assemble(
        &self,
        count: usize,
        signatures: impl Iterator<Item = (Participant, Signature)>,
    ) -> Result<Bytes, AssemblyError> {
        let n = self.0.committee.size();
        let mut held: Vec<Option<Signature>> = vec![None; n];
        let mut found = 0;
        for (signer, signature) in signatures {
            let slot = held.get_mut(usize::from(signer)).ok_or(AssemblyError::UnknownSigner(signer))?;
            if slot.replace(signature).is_some() {
                return Err(AssemblyError::DuplicateSigner(signer));
            }
            found += 1;
        }
        if found < count {
            return Err(AssemblyError::InsufficientAttestations(count as u32, found as u32));
        }
        let chosen: Vec<(usize, Signature)> =
            held.into_iter().enumerate().filter_map(|(i, s)| Some((i, s?))).take(count).collect();
        let who: Vec<usize> = chosen.iter().map(|(i, _)| *i).collect();
        let mut out = BytesMut::with_capacity(list::size(n, count));
        out.put_slice(&list::encode_head(n, &who).ok_or(AssemblyError::RecoveryFailed)?);
        for (_, signature) in &chosen {
            out.put_slice(signature.as_ref());
        }
        Ok(out.freeze())
    }
}

impl<P: PublicKey, B: Backend> Clone for Voters<P, B> {
    fn clone(&self) -> Self {
        Self(self.0.clone())
    }
}

impl<P: PublicKey, B: Backend> Debug for Voters<P, B> {
    fn fmt(&self, f: &mut Formatter<'_>) -> FmtResult {
        write!(f, "Voters({} members)", self.0.committee.size())
    }
}

/// A signature that has passed, with all that the check read besides the key.
struct Passed {
    message: Vec<u8>,
    signature: Signature,
}

/// Adds an entry, and drops the oldest if the queue is full.
fn remember(queue: &mut VecDeque<Passed>, entry: Passed) {
    if queue.len() == REMEMBERED {
        queue.pop_front();
    }
    queue.push_back(entry);
}

/// One party's view of a term: the voters, its own place and key if it has them, and the signatures
/// that it verified last. `Verify` is a function of key, message and signature, so a
/// remembered result is the result. A member's signatures fill only its own queue. Whoever shows
/// older valid signatures of a member can empty this queue, which costs checks again.
pub struct Party<P: PublicKey, B: Backend> {
    voters: Voters<P, B>,
    me: Option<Membership>,
    secret: Option<VoteSecret<B>>,
    passed: Arc<Vec<Mutex<VecDeque<Passed>>>>,
    signed: Arc<Mutex<VecDeque<Passed>>>,
}

impl<P: PublicKey, B: Backend> Party<P, B> {
    fn build(voters: Voters<P, B>, me: Option<Membership>, secret: Option<VoteSecret<B>>) -> Self {
        let passed = (0..voters.committee().size()).map(|_| Mutex::default()).collect();
        Self { voters, me, secret, passed: Arc::new(passed), signed: Arc::default() }
    }

    /// The member `who` with its key, if the committee lists this key for it.
    pub fn signer(voters: Voters<P, B>, who: &P, secret: VoteSecret<B>) -> Option<Self> {
        let index = voters.participants().position(who)?;
        if &voters.committee().members()[index].key != secret.public().bytes() {
            return None;
        }
        Some(Self::build(voters, Some(Membership::Signer(Participant::from_usize(index))), Some(secret)))
    }

    /// The member `who` with no key to sign.
    pub fn member(voters: Voters<P, B>, who: &P) -> Option<Self> {
        let index = voters.participants().position(who)?;
        Some(Self::build(voters, Some(Membership::Member(Participant::from_usize(index))), None))
    }

    /// An observer.
    pub fn verifier(voters: Voters<P, B>) -> Self {
        Self::build(voters, None, None)
    }

    /// The voters.
    pub const fn voters(&self) -> &Voters<P, B> {
        &self.voters
    }

    /// The node's own place.
    pub const fn me(&self) -> Option<Membership> {
        self.me
    }

    /// The node's own place, if it holds a key that may still sign.
    pub fn live(&self) -> Option<Participant> {
        let index = self.me?.signer()?;
        (!B::faulted().load(SeqCst) && self.secret.as_ref()?.is_live()).then_some(index)
    }

    /// Signs `body`.
    ///
    /// Signing is deterministic, and two signatures on one message of which a fault has spoiled one
    /// can show the key, even when both verify. So a message that this validator signed lately gets
    /// the signature that it got then, and a new one is computed twice and verified before it
    /// leaves. If the two differ or the check fails, no vote key signs again in this process: a machine
    /// that faults must not go on signing. There is also no signature if the party has no key or
    /// its key is erased. What is withheld is wiped from the stack, as a best effort.
    pub fn sign(&self, body: &[u8]) -> Option<(Participant, Signature)> {
        let index = self.me?.signer()?;
        let secret = self.secret.as_ref()?;
        if B::faulted().load(SeqCst) || !secret.is_live() {
            return None;
        }
        let signed = message(self.voters.domain(), index.into(), body);
        let memo = || self.signed.lock().unwrap_or_else(|poisoned| poisoned.into_inner());
        if let Some(p) = memo().iter().find(|p| p.message == signed) {
            return Some((index, p.signature.clone()));
        }
        // Unless it is forgotten, it wipes the frames of `twice`. A panic in a backend counts as a fault too.
        struct Withheld(&'static AtomicBool);
        impl Drop for Withheld {
            fn drop(&mut self) {
                ct::wiped!(DEPTH, {
                    self.0.fetch_or(std::thread::panicking(), SeqCst);
                })
            }
        }
        let withheld = Withheld(B::faulted());
        let signature = self.twice(secret, index, body, &signed)?;
        core::mem::forget(withheld);
        remember(&mut memo(), Passed { message: signed, signature: signature.clone() });
        Some((index, signature))
    }

    /// Both computations and their test. They use frames below the caller, which wipes them if no
    /// signature leaves.
    #[inline(never)]
    fn twice(
        &self,
        secret: &VoteSecret<B>,
        index: Participant,
        body: &[u8],
        signed: &[u8],
    ) -> Option<Signature> {
        let (signature, again) = (secret.sign(signed)?, secret.sign(signed)?);
        if signature != again || !self.verify(index, body, &signature) {
            B::faulted().store(true, SeqCst);
            return None;
        }
        Some(Signature(Bytes::copy_from_slice(&signature)))
    }

    /// Whether `signature` is member `signer`'s on `body`.
    pub fn verify(&self, signer: Participant, body: &[u8], signature: &[u8]) -> bool {
        let index = usize::from(signer);
        let Some(key) = self.voters.0.expanded.get(index) else {
            return false;
        };
        let signed = message(self.voters.domain(), index, body);
        let queue = || self.passed[index].lock().unwrap_or_else(|poisoned| poisoned.into_inner());
        if queue().iter().any(|p| p.message == signed && p.signature.as_ref() == signature) {
            return true;
        }
        if !B::verify(key, &signed, signature) {
            return false;
        }
        let signature = Signature(Bytes::copy_from_slice(signature));
        remember(&mut queue(), Passed { message: signed, signature });
        true
    }

    /// Whether `bytes` is a list of valid signatures on `body` by exactly `count` members. It gives
    /// the verdict of `chain_core::list::check`, with the checks spread over `strategy`.
    pub fn check(&self, body: &[u8], count: usize, bytes: &[u8], strategy: &impl Strategy) -> bool {
        let n = self.voters.committee().size();
        let Some(who) = list::signers(n, count, bytes) else {
            return false;
        };
        strategy
            .try_map_collect_vec(who.into_iter().enumerate(), |(j, i)| {
                let signer = Participant::from_usize(i);
                self.verify(signer, body, list::signature(n, bytes, j)).then_some(()).ok_or(())
            })
            .is_ok()
    }

    /// The certificate made of the lowest quorum of signers among `signatures`. Nothing is verified.
    pub fn certificate(
        &self,
        signatures: impl Iterator<Item = (Participant, Signature)>,
    ) -> Result<List, AssemblyError> {
        let bytes = self.voters.assemble(quorum(self.voters.committee().size()), signatures)?;
        List::new(bytes).ok_or(AssemblyError::RecoveryFailed)
    }

    /// Whether `certificate` holds a quorum of valid signatures on `body`.
    pub fn check_certificate(&self, body: &[u8], certificate: &List, strategy: &impl Strategy) -> bool {
        self.check(body, quorum(self.voters.committee().size()), certificate.bytes(), strategy)
    }
}

impl<P: PublicKey, B: Backend> Clone for Party<P, B> {
    fn clone(&self) -> Self {
        Self {
            voters: self.voters.clone(),
            me: self.me,
            secret: self.secret.clone(),
            passed: self.passed.clone(),
            signed: self.signed.clone(),
        }
    }
}

impl<P: PublicKey, B: Backend> Debug for Party<P, B> {
    fn fmt(&self, f: &mut Formatter<'_>) -> FmtResult {
        write!(f, "Party({:?}, {:?})", self.me, self.voters)
    }
}
