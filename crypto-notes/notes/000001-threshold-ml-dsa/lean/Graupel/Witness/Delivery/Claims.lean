import Graupel.Proof.Delivery.Some
import Graupel.Proof.Delivery.Uniform
import Graupel.Proof.Delivery.WitHalves
/-! # Graupel: the witness and the control for the bounds on delivery -/
noncomputable section
namespace Graupel.Luck
open Finset Common Graupel.Live Graupel.Control
open Common.Hop (avg_const bind_true)

theorem batchPasses_const {E : Evaluator} {t : Task} (p : Prop) [Decidable p]
    (h : ∀ T (α : Fin 8 → Streams), (∀ k : Fin 8, k.val ≤ t.extra.val → E.passes (E.eval T (α k))) ↔ p) :
    batchPasses E t = (if p then 1 else 0 : ENNReal).toReal :=
  congrArg _ ((bind_true ..).trans (Eq.trans (congrArg _ (funext fun _ => (bind_true ..).trans (Eq.trans
    (congrArg _ (funext fun _ => Tie.pure_decide (h ..))) (avg_const ..)))) (avg_const ..)))
theorem reached (g : 0.035 ≤ filterRate) : Reached := by
  obtain ⟨E, all, right, alike⟩ := Every.everyBlock
  have passing : Passing E (fun _ => True) 1 0 := ⟨zero_le_one, le_rfl, by
      rw [ENNReal.ofReal_one]; exact ((PMF.toOuterMeasure_apply_eq_one_iff ..).2 fun _ _ => trivial).ge,
    le_of_eq_of_le ((PMF.toOuterMeasure_apply_eq_zero_iff ..).2 (Set.disjoint_left.2 fun _ _ h => h.2 (all _))) zero_le⟩
  refine ⟨E, right, alike, passing, fun _ _ _ _ _ => all _,
    fun t => (batchPasses_const True fun _ _ => iff_true_intro fun _ _ => all _).trans (by simp),
    fun hash T N C t I msg few many most good ⟨a, mem⟩ has => ?_⟩
  obtain ⟨f, key⟩ := signsForSome_of (rate' := 1 / 45000) ideal_outright.2.2.2.2 (by linarith) E
    ⟨hash, fun _ x => x.dist.support_nonempty.some⟩ T N C t I msg few many good ⟨a, mem⟩ has
    _ _ 1 0 a most ((card_le_univ _).trans_eq (Fintype.card_fin 128)) mem (by positivity) right alike passing
  refine ⟨f, le_trans ?_ key⟩
  have small {e : ℝ} (h : e ≤ -30) : (2 : ℝ) ^ e ≤ 2 ^ (-30 : ℤ) := by
    rw [← Real.rpow_intCast]; exact Real.rpow_le_rpow_of_exponent_le one_le_two (by exact_mod_cast h)
  have x := small (e := -35) (by norm_num)
  have y := small (e := -193) (by norm_num)
  have z := small (e := -990) (by norm_num)
  have u := (Uniform.oneBlock (fun _ => True) t a).trans (small (by norm_num))
  simp only [one_pow, mul_one, mul_zero, Pi.zero_apply]
  generalize (2 : ℝ) ^ (-35 : ℝ) = x' at x
  generalize (2 : ℝ) ^ (-193 : ℝ) = y' at y
  generalize (2 : ℝ) ^ (-990 : ℝ) = z' at z
  generalize advGeneratorOn (fun _ => True) t a = u' at u
  norm_num at x y z u ⊢
  linarith
theorem refusing : Refusing := fun E never => ⟨fun t =>
  (batchPasses_const False fun _ _ => iff_false_intro fun h => never _ (h 0 (Nat.zero_le _))).trans (by simp), fun P p η h => by
  have same : (keyGenDist.bind fun κ => (unif Streams).map (κ, ·)).toOuterMeasure
      {x | P x.2 ∧ ¬ E.passes (E.eval x.1.table x.2)} = (unif Streams).toOuterMeasure {α | P α} := by
    rw [PMF.toOuterMeasure_bind_apply]
    simp only [PMF.toOuterMeasure_map_apply, never, not_false_eq_true, and_true, Set.preimage_setOf_eq]
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  exact (ENNReal.ofReal_le_ofReal_iff h.refusal_nonneg).1 (h.often.trans (same ▸ h.seldom))⟩
theorem witnesses (g : 0.035 ≤ filterRate) : Witnesses := ⟨reached g, Halves.byHalves, refusing⟩
end Graupel.Luck
