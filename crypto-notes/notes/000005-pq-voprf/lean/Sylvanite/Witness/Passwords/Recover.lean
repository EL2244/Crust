import Sylvanite.Proof.Math.Passwords.RecoverHonestDefs
import Sylvanite.Proof.Math.Oracle.Basic
/-! The uniform law on a list of passwords. -/
open ENNReal
namespace Sylvanite.Pw.Recover
open Final Final.Model

/-- A uniform password among `s`. -/
theorem dict_uniform {s : Finset Bytes} (hs : s.Nonempty) (g : ℕ) :
    Dict g (g / s.card) (PMF.uniformOfFinset s hs) := by
  intro t ht
  refine (PMF.toOuterMeasure_uniformOfFinset_apply hs {a | a ∈ t}).trans_le ?_
  refine ENNReal.div_le_div_right (Nat.cast_le.2 (le_trans (Finset.card_le_card fun a ha => ?_) ht)) _
  simp only [Finset.mem_filter, Set.mem_setOf_eq] at ha
  exact ha.2

end Sylvanite.Pw.Recover
