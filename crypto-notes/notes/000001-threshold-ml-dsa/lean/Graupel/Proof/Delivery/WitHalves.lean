import Graupel.Proof.Delivery.RowsHop
import Graupel.Witness.Delivery.EveryBlock
import Graupel.Witness.Delivery.Spec
/-! # Graupel: an evaluator that passes by the halves of the table -/
noncomputable section
namespace Graupel.Luck.Halves
open Classical Common Graupel.Live Graupel.Luck.Rows
open Common (avg avg_bind)
open Common.Hop (avg_const avg_map bind_true)
open Graupel.Luck.Tie (avg_event pure_decide)
open scoped ENNReal
set_option maxRecDepth 100000

theorem avg_first (T : Rows) (b x m) (φ : T.R → ℝ≥0∞) : avg (Rows.samples T b x m) (fun r => φ r.1) = avg (unif T.R) φ := by
  cases b
  · exact (avg_map (unif (T.R × T.R)) Prod.fst φ).symm.trans
      (congrArg (avg · φ) (map_unif_onto (AddMonoidHom.fst T.R T.R) Prod.fst_surjective))
  · exact (avg_samples T x m fun r => φ r.1).trans (congrArg _ (funext fun a => avg_const (T.body a x m) (φ a)))
/-- An experiment that reads no more of the rows than the halves c1 under sk tells nothing apart. -/
theorem blind {φ : Trial} (ψ : GeneratorSeed → Pair → Gamma → rowsSk.R → ℝ≥0∞)
    (h : ∀ K s Γ R, value φ K s Γ R = ψ K s Γ R.1.1) : advTable φ = 0 := by
  have a (b) : opened b (value φ) = opened true (value φ) := by simp only [opened, h, avg_const]
  have c (b) : Rows.seeded b (value φ) = Rows.seeded true (value φ) := funext fun w => by
    simp only [Rows.seeded, h, avg_const]
    exact congrArg Rows.keyed (funext fun s => funext fun Γ => congrArg _ (funext fun S =>
      (avg_first rowsSk b _ _ (ψ _ s Γ)).trans (avg_first rowsSk true _ _ (ψ _ s Γ)).symm))
  rw [advTable, advantage, advantage, opening_eq, opening_eq, circular_eq, circular_eq, a false, c false, sub_self, sub_self,
    abs_zero, add_zero]
theorem avg_halves (φ : rowsSk.R → ℝ≥0∞) : avg keyGenDist (fun κ => φ κ.table.halvesSk) = avg (unif rowsSk.R) φ := by
  refine (avg_table fun _ _ _ _ R => φ R.1.1).trans ?_
  simp only [opened, Rows.keyed, avg_const]
  exact (congrArg _ (funext fun s => (congrArg _ (funext fun Γ => (congrArg _ (funext fun sk =>
    avg_first rowsSk true _ _ φ)).trans (avg_const ..))).trans (avg_const ..))).trans (avg_const ..)
/-- E, with the test that the table's halves lie in S. -/
def halving (E : Evaluator) (S : Set rowsSk.R) : Evaluator where
  Block := E.Block × Prop
  eval T α := (E.eval T α, T.halvesSk ∈ S)
  passes b := b.2
  ctNonce b := E.ctNonce b.1
  ctValue T b := E.ctValue T b.1
  ctReject T b := E.ctReject T b.1
  scaled := E.scaled
  scaled_near := E.scaled_near
theorem halving_alike (E S) : (halving E S).Alike := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
theorem byHalves : ByHalves := fun S => by
  obtain ⟨E, all, right, alike⟩ := Every.everyBlock
  refine ⟨halving E S, le_trans (MeasureTheory.measure_mono fun κ bad (h : E.Right κ) =>
    bad ⟨fun α k _ => h.nonce α k (all _), fun α k c i _ g => by have := h.test α k c i (all _) g; rw [alike.value, alike.reject] at this; exact this,
      (halving_alike E S).products κ⟩) right, halving_alike E S,
    fun T T' _ same (h : T.halvesSk ∈ S) => (Set.mem_of_eq_of_mem (congrArg (·.1.1) same).symm h : T'.halvesSk ∈ S),
    fun _ _ => Iff.rfl,
    fun t a => ⟨congrArg ENNReal.toReal ?_, blind (fun K s Γ h => value (attemptTrial (ownTest (halving E S)) t a) K s Γ ((h, 0), 0))
      fun _ _ _ _ => rfl, blind (fun K s Γ h => value (batchTrial (ownTest (halving E S)) t) K s Γ ((h, 0), 0))
      fun _ _ _ _ => rfl⟩, fun P p η h => ?_⟩
  · refine (bind_true ..).trans (Eq.trans (b := avg keyGenDist fun κ => if κ.table.halvesSk ∈ S then 1 else 0) (congrArg _ (funext fun κ => (bind_true ..).trans (Eq.trans (congrArg _ (funext fun α =>
      pure_decide (P' := κ.table.halvesSk ∈ S) ⟨fun g => g 0 (Nat.zero_le _), fun g _ _ => g⟩)) (avg_const ..)))) ?_)
    exact (avg_halves fun x => if x ∈ S then 1 else 0).trans (avg_event _ (· ∈ S))
  · have same : (keyGenDist.bind fun κ => (unif Streams).map (κ, ·)).toOuterMeasure
        {x | P x.2 ∧ ¬ (halving E S).passes ((halving E S).eval x.1.table x.2)} =
        (unif Streams).toOuterMeasure {α | P α} * (1 - (unif rowsSk.R).toOuterMeasure S) := by
      rw [← outer_compl, show Sᶜ = {x | x ∉ S} from rfl, ← @avg_event _ (unif rowsSk.R) (· ∉ S) fun _ => inferInstance, ← avg_halves,
        PMF.toOuterMeasure_bind_apply, avg, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun κ => ?_
      rw [PMF.toOuterMeasure_map_apply, mul_left_comm]
      by_cases m : κ.table.halvesSk ∈ S <;> simp [halving, m]
    have le := (mul_le_mul_left h.often _).trans (same ▸ h.seldom)
    have fin : (unif rowsSk.R).toOuterMeasure S ≤ 1 := outer_le_one ..
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top le
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal h.rate_nonneg, ENNReal.toReal_ofReal h.refusal_nonneg,
      ENNReal.toReal_sub_of_le fin ENNReal.one_ne_top, ENNReal.toReal_one] at this
end Graupel.Luck.Halves
