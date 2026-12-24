import Graupel.Moves.Quantum.Witness.Spec
/-! # Across resharing under adaptive corruption, with calls in superposition: the term on capsules has content

The claim takes a toy KEM whose capsule is its key, on a line of two committees with one member each. An adversary that
corrupts no machine reads a capsule from a greeting and calls the PRF under it. The reductions to IND-CCA see this call. The
adversary forges nothing, so the claim does not show that the bound fails without this term. Its call is a classical one, and
the hash kinds is no secure hash. -/
noncomputable section
namespace Graupel.Reshare.Moves.Steady.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Reshare.Moves.Control
open Graupel.Reshare.Control (capsulesIn)
variable {E : Evaluator} {S : Source}

/-- The toy KEM. -/
abbrev showing : Kem := ⟨Unit, Unit, Key, .pure ((), ()), fun _ c => (c, c), fun _ c => c, fun _ => []⟩
/-- Two committees with one member each. -/
abbrev singles : Line := ⟨1, fun _ => 1, fun _ => 1⟩
/-- Asks the new party to begin the move, reads its capsule k for the old signer, calls the PRF under the key k on an input that
names k as the sender's capsule, and returns f. -/
def reader (F : Prims E singles showing.CT) (c : S.Choice) (d : Change) (f : Bytes × Sig) : Adversary (kem := showing) F S :=
  around F S ∅ c d fun y => do
    let o ← say F (1, 0) 0 (order y.1.pk ⟨0, 0, {0}, 1⟩)
    let k := (capsulesIn o 0).getD 0
    let _ ← asks F (call (R := Query.Ans) (.inr (k, .pair 0 0 0 k k)))
    pure f
/-- The reader meets the counts with one oracle call and one request. On the way there and on the way back, the advantages
against IND-CCA sum to almost 1, so its limit is at least 1. -/
def Noticed : Prop := ∀ (E : Evaluator) (F : Prims E singles showing.CT) S (σ : Seeded showing) c (d : Change) f, F.hash = kinds → d.handle = none →
  let B := classical (kem := showing) F (reader (S := S) F c d f)
  Capped F B 0 0 1 3 (fun _ => 1) 2 ∧ (∀ back, 1 - 6 / 2 ^ 256 ≤ advSlots σ (fun _ => 1) back F S B) ∧
  ∀ D table rel ε δ γ, 0 ≤ ε → 0 ≤ δ → 0 ≤ γ → 1 ≤ limit F D table σ B rel ε δ γ 0 0 1 3 (fun _ => 1) 2
end Graupel.Reshare.Moves.Steady.Control
