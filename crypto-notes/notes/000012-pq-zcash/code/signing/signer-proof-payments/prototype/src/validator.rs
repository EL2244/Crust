//! Validators. The evidence is the object, then one blinded key for each payment; in the pool a lone payment adds its key proof.
use crate::host::Version;
use crate::ideal::{self, Ideal};
use crate::merge::Merged;
use crate::statement::*;
use crate::witness::LINK_ID;
use crate::Setting;
use circuits::host::System;
use circuits::program::words;
use ledger::bundle::Body;
use ledger::stamp::Prover;
use ledger::witness::Witness;
use ledger::{bytes, word, W, Z};
use prover::node::Object;

/// The baseline's Check: the bytes are an object of this circuit with this root.
pub trait Check: Prover {
    fn check(&self, id: usize, root: &W, object: &[u8]) -> bool;
    /// For tests: a step that goes on whether or not the witness and the children are right.
    fn forced(&mut self, children: &[&Self::Object], wit: &Witness) -> Self::Object;
}

impl Check for Ideal {
    fn check(&self, id: usize, root: &W, object: &[u8]) -> bool {
        object == self.bytes(&ideal::Object { id, out: *root, failed: vec![] })
    }
    fn forced(&mut self, children: &[&ideal::Object], wit: &Witness) -> ideal::Object {
        self.step(children, wit)
    }
}

/// Real proofs. A step that the prover refuses gives an empty object.
pub struct Real<'a>(pub &'a mut System);
impl Prover for Real<'_> {
    type Object = Object;
    fn step(&mut self, children: &[&Object], wit: &Witness) -> Object {
        self.0.step(children, wit).unwrap_or_default()
    }
    fn bytes(&self, o: &Object) -> Vec<u8> {
        o.bytes()
    }
}
impl Check for Real<'_> {
    fn check(&self, id: usize, root: &W, object: &[u8]) -> bool {
        let frames = &self.0.proofs.frames;
        let s = frames.spec(id as u64);
        let (n, w) = (frames.acc_words(s.id), words(object));
        object.len() == if id == 65 { 59840 } else { 80864 }
            && self.0.proofs.check(&Object { id: s.id, rank: s.rank, out: *root, acc: w[..n].to_vec(), proof: w[n..].to_vec() })
    }
    fn forced(&mut self, children: &[&Object], wit: &Witness) -> Object {
        self.0.forced(children, wit)
    }
}

pub fn riding_evidence<P: Prover>(p: &P, v: &Version<P::Object>) -> Vec<u8> {
    [p.bytes(&v.node.object), v.extra()].concat()
}

pub fn merged_evidence<P: Prover>(p: &P, m: &Merged<P::Object>) -> Vec<u8> {
    [p.bytes(&m.node.object), bytes(&m.payments.iter().map(|x| x.u).collect::<Vec<_>>())].concat()
}

/// Admission of a lone payment to the pool.
pub fn admit<P: Check>(s: &Setting, p: &P, body: &Body, anchor: &W, evidence: &[u8]) -> bool {
    let Some(n) = evidence.len().checked_sub(32 + s.fmt.shape.bytes()) else { return false };
    let payment = Payment { body: body.clone(), u: word(&evidence[n..n + 32]) };
    s.riding_root(&payment, anchor, &evidence[n + 32..]).is_some_and(|r| p.check(LINK_ID, &r, &evidence[..n]))
}

/// A merged list, in the pool or in a block.
pub fn accept<P: Check>(s: &Setting, p: &P, bodies: &[Body], anchor: &W, block: bool, evidence: &[u8]) -> bool {
    let Some(n) = evidence.len().checked_sub(32 * bodies.len()) else { return false };
    let u = |i: usize| evidence.get(n + 32 * i..n + 32 * i + 32).map_or(Z, word);
    let payments: Vec<Payment> = bodies.iter().enumerate().map(|(i, b)| Payment { body: b.clone(), u: u(i) }).collect();
    s.merged_root(&payments, anchor).is_some_and(|r| p.check(if block { 65 } else { 7 }, &r, &evidence[..n]))
}
