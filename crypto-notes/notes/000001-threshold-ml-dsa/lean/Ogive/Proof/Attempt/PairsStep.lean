import Ogive.Proof.Plan.Attempt
import RimeCapped.Proof.Basics
import Rime.Proof.Figures.JointStep
import Common.Tools.Renyi
import Common.Tools.Ratio
/-! # A flag and a release as one step, and a step behind a nearly uniform value -/
noncomputable section
namespace Ogive.Pairs
open Classical Common Real
open scoped ENNReal
open Rime.Constants (moment after after_apply term_mul map_inj_apply)
open RimeCapped (coin tsum_option)
variable {X Y Z : Type} {a : ℝ}

theorem moment_eq (a : ℝ) (p q : PMF X) : moment a p q = renyi a p q := (renyi_eq_sum a p q).symm
theorem coin_eq {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : coin r = Rime.Constants.coin r := PMF.ext fun
  | true => by rw [RimeCapped.coin_true h1, Rime.Constants.coin_true h1]
  | false => by rw [RimeCapped.coin_false h0 h1, Rime.Constants.coin_false h0 h1]
/-- A value, released if its flag is set. -/
def released (x : PMF X) (k : X → PMF Bool) : PMF (Option X) := x.bind fun y => (k y).map fun b => if b then some y else none
/-- A coin, and a value that is released if the coin falls. -/
def offered (b : PMF Bool) (q : PMF X) : PMF (Option X) := b.bind fun b => q.map fun z => if b then some z else none
theorem released_some (x : PMF X) (k : X → PMF Bool) (y : X) : released x k (some y) = x y * k y true := by
  rw [released, PMF.bind_apply, tsum_eq_single y]
  · rw [PMF.map_apply, tsum_bool]; simp
  · intro z hz; rw [PMF.map_apply, tsum_bool]; simp [hz.symm]
theorem released_none (x : PMF X) (k : X → PMF Bool) : released x k none = x.bind k false := by
  rw [released, PMF.bind_apply, PMF.bind_apply]
  exact tsum_congr fun y => by rw [PMF.map_apply, tsum_bool]; simp
theorem offered_some (b : PMF Bool) (q : PMF X) (y : X) : offered b q (some y) = b true * q y := by
  rw [offered, PMF.bind_apply, tsum_bool]
  simp only [Bool.false_eq_true, if_false, if_true, map_inj_apply (Option.some_injective X)]
  simp [PMF.map_apply]
theorem offered_none (b : PMF Bool) (q : PMF X) : offered b q none = b false := by
  rw [offered, PMF.bind_apply, tsum_bool]; simp [PMF.map_apply, q.tsum_coe]
/-- The moment of a flag with its release. -/
theorem renyi_released (x q : PMF X) (k : X → PMF Bool) (b : PMF Bool) {f r T : ℝ≥0∞} (h0 : x.bind k true ≠ 0)
    (hf : moment a (x.bind k) b ≤ 1 + f) (hr : moment a (after x k (· = true)) q ≤ 1 + r) (hT : x.bind k true ^ a * b true ^ (1 - a) ≤ T) :
    renyi a (released x k) (offered b q) ≤ 1 + f + T * r := by
  rw [renyi_eq_sum, tsum_option]
  simp only [released_some, released_none, offered_some, offered_none]
  have top := (x.bind k).apply_ne_top
  have e (y : X) : x y * k y true = x.bind k true * after x k (· = true) y := by
    rw [after_apply h0, ← mul_assoc, ENNReal.mul_inv_cancel h0 (top _), one_mul]
  simp only [e, term_mul (top _) (b.apply_ne_top _) (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), ENNReal.tsum_mul_left]
  rw [moment, tsum_bool] at hf
  refine (add_le_add_right (mul_le_mul_right hr _) _).trans ?_
  rw [mul_add, mul_one, ← add_assoc]
  exact add_le_add hf (mul_le_mul_left hT _)

/-- A value of the law p, named by e, and then a step. -/
def behind (e : X → Y) (p : PMF X) (k : X → PMF Z) : PMF (Y × Z) := p.bind fun v => (k v).map (e v, ·)
theorem behind_apply {e : X → Y} (he : Function.Injective e) (p : PMF X) (k : X → PMF Z) (v : X) (z : Z) :
    behind e p k (e v, z) = p v * k v z := by
  rw [behind, PMF.bind_apply, tsum_eq_single v]
  · rw [map_inj_apply (f := (e v, ·)) fun _ _ h => (Prod.mk.inj h).2]
  · intro v' hv; rw [PMF.map_apply]; simp [he.eq_iff, hv.symm]
theorem behind_off {e : X → Y} (p : PMF X) (k : X → PMF Z) {V : Y} (h : ∀ v, e v ≠ V) (z : Z) : behind e p k (V, z) = 0 := by
  rw [behind, PMF.bind_apply]; simp [PMF.map_apply, fun v => (h v).symm]
theorem fst_le (P : PMF (Y × Z)) (V : Y) : P.map Prod.fst V ≤ ∑' z, P (V, z) := by
  rw [PMF.map_apply, ENNReal.tsum_prod', tsum_eq_single V fun V' h => by simp [h.symm]]; simp
theorem moment_behind (ha : 1 < a) {e : X → Y} (he : Function.Injective e) {p p' : PMF X} {k k' : X → PMF Z} {K γ : ℝ≥0∞} (hp : RatioLe K p p')
    (hk : ∀ v, renyi a (k v) (k' v) ≤ γ) (V : Y) :
    ∑' z, behind e p k (V, z) ^ a * behind e p' k' (V, z) ^ (1 - a) ≤ p'.map e V * (K ^ a * γ) := by
  have a0 : 0 < a := by linarith
  by_cases h : ∃ v, e v = V
  · obtain ⟨v, rfl⟩ := h
    simp only [behind_apply he, term_mul (p.apply_ne_top _) (p'.apply_ne_top _) (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
      ENNReal.tsum_mul_left, map_inj_apply he, ← renyi_eq_sum]
    rw [← mul_assoc]
    refine mul_le_mul' ((mul_le_mul_left (ENNReal.rpow_le_rpow (hp v) a0.le) _).trans_eq ?_) (hk v)
    rw [ENNReal.mul_rpow_of_nonneg _ _ a0.le, mul_assoc, split_rpow (p'.apply_ne_top v) a0, mul_comm]
  · simp [behind_off p k (not_exists.1 h), a0]
end Ogive.Pairs
