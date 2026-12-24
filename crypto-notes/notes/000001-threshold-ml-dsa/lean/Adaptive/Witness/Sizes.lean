import Adaptive.Statement.Masked
import Common.Basic
/-! Masked sessions at 17 of 25 over the modulus of ML-DSA, with 16 corruptions. -/

namespace Adaptive.Witness.Sizes

open Common

/-- Parties at the points 1 to 25. Each set of 17 or more is a session, and its core holds all signers but 16. -/
def large (V W X : Type) (commit : X → W) (respond : X → V) :
    Session.Setting 25 {S : Finset (Fin 25) // 17 ≤ S.card} Fq V W X where
  point i := (i.1 + 1 : ℕ)
  signers S := S.1
  core S := S.1.card - 16
  commit := commit
  respond := respond

/-- The premises of the claim on masked sessions hold for all sets of 17 or more signers among 25, at degree 16 and 16
corruptions, for any nonces and maps. -/
theorem fits (V W X : Type) (commit : X → W) (respond : X → V) : let P := large V W X commit respond
    Function.Injective P.point ∧ (∀ i, P.point i ≠ 0) ∧ 16 ≤ 16 ∧ 16 ≤ 25 ∧
      ∀ S, (P.signers S).card = 16 + P.core S ∧ 16 < (P.signers S).card := by
  have val (i : Fin 25) : ((i.1 + 1 : ℕ) : Fq).val = i.1 + 1 := ZMod.val_cast_of_lt (by have := i.2; simp only [q]; omega)
  refine ⟨fun i j h => Fin.ext ?_, fun i h => ?_, le_rfl, by norm_num, fun S => ?_⟩
  · have := congrArg ZMod.val h
    simp only [large, val] at this; omega
  · have := congrArg ZMod.val h
    simp only [large, val, ZMod.val_zero] at this; omega
  · have := S.2
    simp only [large]; omega

end Adaptive.Witness.Sizes
