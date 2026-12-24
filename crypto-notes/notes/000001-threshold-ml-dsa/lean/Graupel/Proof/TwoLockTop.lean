import Graupel.LockHides.Proof.Top
import Graupel.Proof.LockCount
import Graupel.Proof.TwoLockCount
open Common.Hop Graupel.Lock
namespace Graupel.Proof.Two.Lock
export Graupel.Lock (Family Setting has_middle has_unset ideal layer mass outcome turn)
export Graupel.Proof.Lock (near)
end Graupel.Proof.Two.Lock
noncomputable section
namespace Graupel.Proof.Two.Lock
open Classical Function Common Graupel.Proof.Hops
variable {S : Setting}

variable (T : Tools) (fits : S.Fits) (B : Caller (Lock.Call.Reply S))
include T fits
theorem mid_eq (real : Bool) (m : Fin 5) :
    (problem S.N real).chance ((reduction S m).run B) = mid B (turn m + (!real).toNat) :=
  (has_hybrid real m T.tables fits B).unique fits (has_middle fits _ _ B) fun _ => rfl
theorem mid_step (m : Fin 5) : mid B (turn m) ≤ mid B (turn m + 1) + advantage S.N ((reduction S m).run B ()) := by
  have a : (problem S.N true).chance (fun _ => (reduction S m).run B ()) = mid B (turn m) := mid_eq T fits B true m
  have b : (problem S.N false).chance (fun _ => (reduction S m).run B ()) = mid B (turn m + 1) := mid_eq T fits B false m
  rw [advantage, a, b]
  linarith [le_abs_self (mid B (turn m) - mid B (turn m + 1))]
theorem mid_le : mid B 0 ≤ mid B 5 + advantages S B := by
  have a : mid B 0 ≤ mid B 1 + _ := mid_step T fits B 3
  have b : mid B 1 ≤ mid B 2 + _ := mid_step T fits B 2
  have c : mid B 2 ≤ mid B 3 + _ := mid_step T fits B 1
  have d : mid B 3 ≤ mid B 4 + _ := mid_step T fits B 0
  have e : mid B 4 ≤ mid B 5 + _ := mid_step T fits B 4
  rw [advantages, Fin.sum_univ_five]
  linarith
theorem real_eq : (real S).chance B = (Redraw.game Family false S.cap mass).chance ((layer secrets (outcome S 0)).run B) :=
  (has_real T.tables secrets B).unique fits (has_unset fits _ _ B) fun _ => rfl
theorem ideal_eq : (ideal S).chance B = (Redraw.game Family false S.cap mass).chance ((layer secrets (outcome S 5)).run B) :=
  (has_ideal T.tables B).unique fits (has_unset fits _ _ B) fun _ => rfl
omit fits B
theorem bound : HidesWithin := fun S fits B v bounds => by
  intro x e hx he
  have set : Near ((real S).chance B) (mid B 0) x e := real_eq T fits B ▸ near T secrets _ false B v bounds
  have unset : Near (mid B 5) ((ideal S).chance B) x e := ideal_eq T fits B ▸ near T secrets _ true B v bounds
  have L : 0 ≤ advantages S B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have first : Near ((real S).chance B) (mid B 5) x (advantages S B + e) :=
    chains.2.2.1 _ _ _ _ _ _ _ (by linarith [mid_le T fits B]) le_rfl set
  have := chains.2.1 _ _ _ _ _ _ _ (chance_nonneg ..) (add_nonneg (chance_nonneg ..) he) (add_nonneg L he) hx first unset
  exact chains.2.2.1 _ _ _ _ _ _ _ (by linarith) (by linarith) this
end Graupel.Proof.Two.Lock
