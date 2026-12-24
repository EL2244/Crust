import Graupel.Moves.Quantum.Statement.WeakSolvers
import Graupel.Moves.Quantum.Witness.ShownSpec
/-! # Across resharing, by weak tests: the term on capsules has content

The claim takes the setting of Witness/ShownSpec: a toy KEM whose capsule is its key, a line of two committees with one member
each, and an adversary that corrupts no machine, reads a capsule from a greeting and calls the PRF under it. The solvers that
report classical finds see this call. The adversary forges nothing, so the claim does not show that the bound fails without
this term. Its call is a classical one, so the claim says nothing on the families that test layers or read one call. The hash
kinds is no secure hash. -/
noncomputable section
namespace Graupel.Reshare.Moves.Steady.Weak.Control
open Classical Common Graupel.Reshare.Moves.Control
open Steady.Control (showing singles classical)

/-- The reader meets the counts with one oracle call and one request. On the way there and on the way back, the advantages of the
solvers for classical finds sum to almost 1. So each bound a on the advantages is almost 1, for each walk, and the limit is at
least 1. -/
def Noticed : Prop := ∀ (E : Evaluator) (F : Prims E singles showing.CT) S (σ : Seeded showing) c (d : Change) f, F.hash = kinds → d.handle = none →
  let B := classical (kem := showing) F (Steady.Control.reader (S := S) F c d f); let n : singles.Place → ℕ := fun _ => 1
  Capped F B 0 0 1 3 n 2 ∧ 8 * 0 * 0 + strings n 1 < 2 ^ 256 ∧ (∀ back, 1 - 6 / 2 ^ 256 ≤ ∑ e, advTester F σ n back B e true 1) ∧
  ∀ s J a a', 0 < s → Priced F σ n B 0 1 s J a a' → 1 - 6 / 2 ^ 256 ≤ a ∧ ∀ D table rel ε δ γ, 0 ≤ ε → 0 ≤ δ → 0 ≤ γ →
    1 ≤ limit F D table B rel ε (beside n 2 s J a a' 0 0 1) (under n 2 a a' δ γ 0 0 1 3) 0 0 1 3
end Graupel.Reshare.Moves.Steady.Weak.Control
