import Graupel.LockHides.Proof.Hybrid
import Graupel.LockHides.Proof.Cost
import Graupel.LockHides.Proof.Support
import Common.Hops.Proof.Table
import Common.Hops.Proof.PassMeets
import Common.OracleGames.Proof.Chains
/-! # The chain from the real game to the ideal game -/
noncomputable section
namespace Graupel.Lock
open Classical Function Common Common.Hop
variable {S : Setting}
def mid (B : Caller (Call.Reply S)) (s : ℕ) : ℝ :=
  (Redraw.game Family true S.cap mass).chance ((layer secrets (outcome S s)).run B)
variable (fits : S.Fits) (B : Caller (Call.Reply S))
include fits
theorem mid_eq (real : Bool) (m : Fin 5) :
    (problem S.N real).chance ((reduction S m).run B) = mid B (turn m + (!real).toNat) :=
  (has_hybrid real m Moment.tables fits B).unique fits (has_middle fits _ _ B) fun _ => rfl
theorem mid_step (m : Fin 5) : mid B (turn m) ≤ mid B (turn m + 1) + advantage S.N ((reduction S m).run B ()) := by
  have a : (problem S.N true).chance (fun _ => (reduction S m).run B ()) = mid B (turn m) := mid_eq fits B true m
  have b : (problem S.N false).chance (fun _ => (reduction S m).run B ()) = mid B (turn m + 1) := mid_eq fits B false m
  rw [advantage, a, b]
  linarith [le_abs_self (mid B (turn m) - mid B (turn m + 1))]
theorem mid_le : mid B 0 ≤ mid B 5 + advantages S B := by
  have a : mid B 0 ≤ mid B 1 + _ := mid_step fits B 3
  have b : mid B 1 ≤ mid B 2 + _ := mid_step fits B 2
  have c : mid B 2 ≤ mid B 3 + _ := mid_step fits B 1
  have d : mid B 3 ≤ mid B 4 + _ := mid_step fits B 0
  have e : mid B 4 ≤ mid B 5 + _ := mid_step fits B 4
  rw [advantages, Fin.sum_univ_five]
  linarith
theorem real_eq : (real S).chance B = (Redraw.game Family false S.cap mass).chance ((layer secrets (outcome S 0)).run B) :=
  (has_real Moment.tables secrets B).unique fits (has_unset fits _ _ B) fun _ => rfl
theorem ideal_eq : (ideal S).chance B = (Redraw.game Family false S.cap mass).chance ((layer secrets (outcome S 5)).run B) :=
  (has_ideal Moment.tables B).unique fits (has_unset fits _ _ B) fun _ => rfl
omit fits B
theorem bound : HidesWithin := fun S fits B v bounds => by
  intro x e hx he
  have set : Near ((real S).chance B) (mid B 0) x e := real_eq fits B ▸ near secrets _ false B v bounds
  have unset : Near (mid B 5) ((ideal S).chance B) x e := ideal_eq fits B ▸ near secrets _ true B v bounds
  have L : 0 ≤ advantages S B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have first : Near ((real S).chance B) (mid B 5) x (advantages S B + e) :=
    chains.2.2.1 _ _ _ _ _ _ _ (by linarith [mid_le fits B]) le_rfl set
  have := chains.2.1 _ _ _ _ _ _ _ (chance_nonneg ..) (add_nonneg (chance_nonneg ..) he) (add_nonneg L he) hx first unset
  exact chains.2.2.1 _ _ _ _ _ _ _ (by linarith) (by linarith) this
theorem counted : Hides := fun S fits B n calls => by
  have pos : 0 ≤ mass := by unfold mass; positivity
  have L : 0 ≤ advantages S B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have := bound S fits B (Gains.counted n) ((Pass.meets _ _ _ _ _).1 B n fun _ => calls) le_rfl
    (by simp only [Gains.counted]; positivity)
  simp only [Gains.counted, Near, mul_zero, add_zero, Nat.cast_one, one_mul] at this
  have c := chance_nonneg (ideal S) B
  rw [Real.sqrt_le_sqrt_iff (by positivity)] at this
  linarith
theorem quantum : HidesQuantum := fun S fits B n d h caps => by
  have pos : 0 ≤ mass := by unfold mass; positivity
  have := bound S fits B.shadow (Gains.quantum n d h) ((Pass.meets _ _ _ _ _).2 B n d h caps) (Real.sqrt_nonneg _)
    (by simp only [Gains.quantum]; positivity)
  simp only [Gains.quantum, Nat.cast_one, one_mul] at this
  intro e
  rwa [show (n + (S.cap + h) : ℝ) = n + h + S.cap by ring] at this
end Graupel.Lock
