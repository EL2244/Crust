import Refine.RimeWiderBound.Statement.Ends
/-! # The bound sessions of the crate rime-wider compute their specification

Three modules bound.rs of the crate are translated to Lean over the translation of the rest (Rust.RimeWiderBound), and the hashes of the fourth apart
(Rust.RimeWiderBoundHash). The claims say
that their calls compute the option "Bound sessions" of specs/rime-wider.md on all incoming bytes at the nine rows, whatever
functions answer the outside calls with values of the standard lengths. No game is stated in Lean for this option, so the claims carry no bound on forgery, and none says
what the option gives against a copied state or against fresh bytes that repeat.

To read: Statement/Steps writes the option and adds a Load for measurements on one signer set, Statement/Calls holds one claim for each call, and Statement/Ends says what the hashes
compute, that a signature verifies, what the steps give among honest signers, and which runs are witnessed. All build on
Refine.RimeWider.Statement, whose limits hold here too.

States are values here. That an offer or a state is used once, that a failed (V13) uses the state up and that fresh bytes are fresh
rest on Rust's moves and on the caller. No claim says that a cover hides a seed, that a gate is hard to guess, that (V13) compares in
constant time or that it comes before all other work. That a key of one form stays out of the calls of the other has no claim. It
rests on Rust's types, which are erased in Lean, and on the tag in a parcel, which reads the head of the record. One law asks that the weights of posterior.rs read no mark. Rows that a caller makes have one claim, that both Loads refuse them. No claim covers Signer::stored. -/
namespace Refine.RimeWider.Bound
/-- Relations exist under which the calls of the option compute its specification, beside the claims of the plain form on keys, runs
and heads. -/
def Refines : Prop := ∀ [rime_wider.Bound] φ, Computes φ → Hashes φ → ∃ (R : Links) (B : States),
  (RimeWider.KeyClaims φ R ∧ RunClaims φ R ∧ MeasuredClaims φ R ∧ NamedClaims φ R) ∧ KeyClaims φ R ∧
  (∀ x a, R.signer x a → PartyClaims φ R B x a (a.flag φ) fun _ => True) ∧
  (∀ Λ x a, R.limited Λ x a → PartyClaims φ R B x a (a.flagIn φ Λ) (· ∈ Λ)) ∧ ∀ y g, R.group y g → LeadClaims φ B y g
end Refine.RimeWider.Bound
