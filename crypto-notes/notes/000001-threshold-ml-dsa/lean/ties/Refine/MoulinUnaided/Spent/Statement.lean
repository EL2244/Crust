import Refine.MoulinUnaided.Statement.Sign
import Refine.MoulinUnaided.Statement.Game
import MoulinUnaided.Witness.Main
/-! # A prepared attempt meets one request

The games on the code leave the spent attempts to the model. These claims follow the code's own record. A signer's batch takes any
list of the two calls that start a request, and each start takes attempts out of it. No place is taken twice, and a session starts on just
the attempts that it took. No claim joins this record to the model's. A copy of the batch is outside: without the feature internals the
crate gives Prepared no copy, which the translation does not show. The last claim is a forger for the game of Statement/Game. -/
noncomputable section
namespace Refine.MoulinUnaided.Wire
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Common.Threshold _root_.Moulin _root_.MoulinUnaided Rust moulin_unaided moulin_mpc Classical

/-- The two calls that start a request at a signer. -/
inductive Start | sign (sharing y msg : Bytes) | keyFile (mark y : Bytes)
def Batch.call (O : Calls) (b : Batch) : Start → Except Abort (Party Request × Bytes) × Batch
  | .sign s y m => b.sign O s y m
  | .keyFile k y => b.signKeyFile O k y
/-- The numbers ns left the batch b for a session that holds just their attempts. -/
def Took (b b' : Batch) (r : Except Abort (Party Request × Bytes)) (ns : List ℕ) : Prop := ns.Nodup ∧
  (∀ n ∈ ns, (b.left.getD n none).isSome) ∧ (∀ n, b'.left.getD n none = if n ∈ ns then none else b.left.getD n none) ∧
  ∀ x, r = .ok x → ns ≠ [] ∧ x.1.state.flight = .w (ns.filterMap (b.left.getD · none))
/-- The numbers that a list of calls takes, call by call. -/
inductive Taken (O : Calls) : Batch → List Start → List (List ℕ) → Prop
  | nil (b) : Taken O b [] []
  | cons {b c cs ns l} : Took b (b.call O c).2 (b.call O c).1 ns → Taken O (b.call O c).2 cs l → Taken O b (c :: cs) (ns :: l)
/-- **On the specification**, each list of calls takes numbers, none twice and each of an attempt that the batch held at first. -/
def Once : Prop := ∀ O b cs, ∃ l, Taken O b cs l ∧ ∀ l, Taken O b cs l → l.flatten.Nodup ∧ ∀ n ∈ l.flatten, (b.left.getD n none).isSome
/-- **On the code.** Each of the two calls gives the specification's session and batch, and it empties just the places that this session took. -/
def OnceOnCode : Prop := ∀ [Ext], Wide → ∀ H, Reads H → ∀ p b, PreparedIs p b →
  let Spent (c : Start) (r : core.result.Result _ Abort × sign.Prepared) := let z := b.call calls c; ∃ ns, Took b z.2 z.1 ns ∧
    Ends (fun (x : _ × alloc.vec.Vec U8) z => PartyIs (·.channel) (SigningIs H b.fixed b.ch) x.1 (some z.1) ∧ bytes x.2.val = z.2) r.1 z.1 ∧
    PreparedIs r.2 z.2 ∧ ∀ n, (r.2.attempts.val.getD n none).isSome ↔ (p.attempts.val.getD n none).isSome ∧ n ∉ ns
  (∀ s y m : Slice U8, sign.Prepared.sign p s y m ⦃ Spent (.sign (bytes s.val) (bytes y.val) (bytes m.val)) ⦄) ∧
  ∀ mark (y : Slice U8), sign.Prepared.sign_key_file p mark y ⦃ Spent (.keyFile (bytes mark.bytes.val) (bytes y.val)) ⦄
end Refine.MoulinUnaided.Wire
namespace Refine.MoulinUnaided
open Common Common.Threshold _root_.Moulin _root_.MoulinUnaided
/-- **The goal of the bounds is no empty event.** In a lenient set-up the forger of MoulinUnaided.Witness, which bets on t₁ = 0, wins
the game on the code with a positive chance, along the model's path. -/
def Forges : Prop := ∀ σ msg, σ.lenient → ∃ A, (onCode σ Witness.caps).relay A = Witness.forger msg ∧
  0 < codeForgery σ Witness.caps (.random IdealSigner.Oracle.law) {1} A
end Refine.MoulinUnaided
