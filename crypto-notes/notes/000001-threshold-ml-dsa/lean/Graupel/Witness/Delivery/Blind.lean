import Graupel.Witness.Delivery.CircuitSpec
import Graupel.Proof.Delivery.All
import Graupel.Witness.Delivery.Claims
import Graupel.Filter.Main
/-! An experiment that does not read the rows pays nothing on the table. -/
noncomputable section
namespace Graupel.Luck
open Graupel.Luck.Rows Graupel.Live Graupel.Control Common Classical Finset
open Common.Hop (avg_const)
attribute [local irreducible] rowsUnderSk rowsUnderOk
/-- An experiment that does not read the rows has no advantage on the table. -/
theorem blind (φ : Trial) (h : ∀ K s Γ R R', φ K s Γ R = φ K s Γ R') : advTable φ = 0 := by
  have o : opened true (value φ) = opened false (value φ) := by
    unfold opened
    refine congrArg Rows.keyed (funext fun s => funext fun Γ => congrArg _ (funext fun g => congrArg _ (funext fun sk =>
      congrArg _ (funext fun r => congrArg _ (funext fun ok => ?_)))))
    have c (b) : avg (Rows.samples rowsOk b ok (payloadOk sk s.1 g ok)) (fun r' => value φ (seedOf sk) s Γ (r, r')) =
        value φ (seedOf sk) s Γ (rowsOf anyTable) :=
      (congrArg _ (funext fun r' => congrArg (· true) (h _ _ _ _ _))).trans (avg_const ..)
    rw [c, c]
  have d : seeded true (value φ) = seeded false (value φ) := by
    funext w
    unfold seeded
    refine congrArg Rows.keyed (funext fun s => funext fun Γ => congrArg _ (funext fun S => ?_))
    have c (b) : avg (Rows.samples rowsSk b (S, w) (payloadSk (S, w) s Γ)) (fun r => avg (unif (rowsOk.R × rowsOk.R)) fun r' =>
        value φ (seedOf (S, w)) s Γ (r, r')) = value φ (seedOf (S, w)) s Γ (rowsOf anyTable) :=
      (congrArg _ (funext fun r => (congrArg _ (funext fun r' => congrArg (· true) (h _ _ _ _ _))).trans (avg_const ..))).trans
        (avg_const ..)
    rw [c, c]
  simp only [advTable, advantage, opening_eq, circular_eq, o, d, sub_self, abs_zero, add_zero]
/-- For an evaluator that passes all blocks, both advantages on the table in RowTest are 0. -/
theorem all_pass (E : Evaluator) (all : ∀ b, E.passes b) (t a) :
    advTable (attemptTrial (ownTest E) t a) = 0 ∧ advTable (batchTrial (ownTest E) t) = 0 := by
  have e : ownTest E = fun _ _ => True := funext fun _ => funext fun _ => eq_true (all _)
  rw [e]
  exact ⟨blind _ fun _ _ _ _ _ => rfl, blind _ fun _ _ _ _ _ => rfl⟩
/-- The premises of RowTest hold together at T = N = 2, and the PRF's advantage is the one term that is left. -/
theorem prfAlone : PrfAlone := by
  obtain ⟨E, all, right, alike⟩ := Every.everyBlock
  refine ⟨E, right, alike, fun _ _ _ _ _ => all _, fun F msg => ?_⟩
  have k := (claims Filter.rate).1.2.2.1 E F 2 2 ∅ ⟨{0, 1}, 0⟩ {0} msg (by simp) (by decide) (by decide) (by simp)
    (by intro a m; rw [mem_singleton.1 m]; show 0 < 7 * (0 + 1); omega) (2 ^ (-990 : ℝ)) 0 (by omega) (by decide) (by simp) (by positivity) right alike
    fun _ _ _ _ _ => all _
  have one : batchPasses E ⟨{0, 1}, 0⟩ = 1 :=
    (batchPasses_const True fun _ _ => iff_true_intro fun _ _ => all _).trans (by simp)
  rw [(all_pass E all _ _).1, (all_pass E all _ 0).2, one] at k
  simpa only [Pi.zero_apply, sub_zero, mul_one] using k
theorem noTableTerms : NoTableTerms := all_pass
end Graupel.Luck
