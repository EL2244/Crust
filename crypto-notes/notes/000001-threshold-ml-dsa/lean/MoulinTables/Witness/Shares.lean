import MoulinTables.Statement.Numbers
import MoulinCores.Witness.Rates

/-! # The key test and the filter pass often

Both bounds come from second moments, by Cantelli's inequality. They are far below the measured shares, 0.99 for keys and 0.69 for challenges. -/
noncomputable section
namespace MoulinTables.Witness
open Common Common.KeyOnly Classical
open Finset hiding image
open MoulinCores (Chal sideSquares)
open MoulinCores.Witness (share_le rest_le)
open scoped ENNReal
set_option maxRecDepth 20000
set_option linter.constructorNameAsVariable false

section Keys
open Graupel.Proof.Sign.Stock hiding A S A_eq sides_eq
open MoulinCores.Witness.Moments (Weight A S light zero_tail side_tail)
/-- The weight 12 on `s₂`. -/
local instance twelve : Weight := ⟨12⟩
theorem second_eq : Weight.second = 12 := rfl
theorem cross_eq {m : ℕ} (s : Vec m ℤ) (k : Fin 256) :
    cross s s k = ∑ j, Graupel.polyMul (Common.part s j) (Graupel.polyConj (Common.part s j)) k := by
  rw [cross, Finset.sum_apply]; rfl
theorem gram_moment (ω : Draw Ix) (k : Fin 256) : ((gram (keyOf ω) k : ℤ) : ℝ) = A k ω := by
  have e : gram (keyOf ω) k = cross (keyOf ω).1 (keyOf ω).1 k + 12 * cross (keyOf ω).2 (keyOf ω).2 k := by simp [gram]
  rw [e, cross_eq, cross_eq, A, Fintype.sum_prod_type]
  refine Eq.trans ?_ (Fin.sum_univ_add (a := 5) (b := 6) _).symm
  simp only [times_conj, Int.cast_add, Int.cast_mul, Int.cast_sum, part_one, part_two, Int.cast_ofNat, mul_sum]
  congr 1 <;> refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  · simp only [light, Z, side, back, Fin.val_castAdd, j.isLt, if_true]
    split_ifs <;> push_cast <;> ring
  · simp only [light, Z, side, back, Fin.val_natAdd, show ¬ 5 + j.val < 5 by omega, if_false, second_eq]
    split_ifs <;> push_cast <;> ring
theorem sides_eq (ω : Draw Ix) : ((sideSquares (gram (keyOf ω)) : ℤ) : ℝ) = S ω := by
  simp only [sideSquares, S, K_def, Int.cast_sum, Int.cast_pow, gram_moment]
/-- `Γ₀` passes 138,100 for at most 0.146 of the keys. -/
theorem long : (#{ω : Draw Ix | ¬ gram (keyOf ω) 0 ≤ 138100} : ℝ) / Fintype.card (Draw Ix) ≤ 0.146 := by
  have c := zero_tail (lam := 20063 / 3) (by norm_num)
  rw [second_eq] at c
  refine le_trans (div_le_div_of_nonneg_right (Nat.cast_le.2 (card_le_card fun ω hω => ?_)) card_pos.le) (c.trans (by norm_num))
  simp only [mem_filter, mem_univ, true_and] at hω ⊢
  have h : (138101 : ℝ) ≤ A 0 ω := by rw [← gram_moment]; exact_mod_cast (by omega : 138101 ≤ gram (keyOf ω) 0)
  norm_num; linarith
/-- The sum of squares passes 1,912,958,658 for at most 0.193 of the keys. -/
theorem spread : (#{ω : Draw Ix | ¬ sideSquares (gram (keyOf ω)) ≤ 1912958658} : ℝ) / Fintype.card (Draw Ix) ≤ 0.193 := by
  have c := side_tail (lam := 657272000) (V := 1031 * 10 ^ 14) (by norm_num) (by rw [second_eq]; norm_num)
  rw [second_eq] at c
  refine le_trans (div_le_div_of_nonneg_right (Nat.cast_le.2 (card_le_card fun ω hω => ?_)) card_pos.le) (c.trans (by norm_num))
  simp only [mem_filter, mem_univ, true_and] at hω ⊢
  have h : (1912958659 : ℝ) ≤ S ω := by
    rw [← sides_eq]; exact_mod_cast (by omega : 1912958659 ≤ sideSquares (gram (keyOf ω)))
  norm_num; linarith
end Keys

/-- A stock key fails the key test with chance at most 0.339. -/
theorem keyFails : Stock.key.toOuterMeasure {s | ¬ KeyTest s} ≤ .ofReal 0.339 := by
  have a := share_le (fun s => ¬ gram s 0 ≤ 138100) long
  have b := share_le (fun s => ¬ sideSquares (gram s) ≤ 1912958658) spread
  refine le_trans (le_trans (MeasureTheory.measure_mono fun s hs => ?_) (MeasureTheory.measure_union_le _ _)) ((add_le_add a b).trans ?_)
  · exact not_and_or.1 hs
  · rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; exact ENNReal.ofReal_le_ofReal (by norm_num)
/-- **A stock key passes the key test with chance at least 0.66.** -/
theorem keysPass : .ofReal 0.66 ≤ Stock.key.toOuterMeasure {s | KeyTest s} :=
  (ENNReal.ofReal_le_ofReal (by norm_num)).trans (rest_le Stock.key KeyTest (by norm_num) keyFails)

section Challenges
open AllLive.Proof.Rate
theorem admitted_iff (c : Chal) : Admitted c ↔ G c ≤ 1250 := by
  simp only [Admitted, sideSquares, G, lags, ← times_conj]; rfl
theorem ballShare (B : Finset Chal) (e : Sphere = B) (E : Chal → Prop) (h : ∀ c ∈ B, E c ↔ Admitted c) :
    0.135499 * (#B : ℝ) ≤ #{c ∈ B | E c} := by
  rw [filter_congr fun c hc => (h c hc).trans ((admitted_iff c).trans (filter_iff c).symm)]
  convert share B e
end Challenges

open AllLive.Proof.Tab in
/-- **A uniform answer of the hash gives an admitted challenge with 49 nonzero coefficients with chance at least 0.135.** -/
theorem challengesPass : .ofReal 0.135 ≤ (unif Out).toOuterMeasure {o | sampleInBall o ∈ Ball ∧ Admitted (sampleInBall o)} := by
  have a := (share _ Ball_nonempty (fun c => c ∈ Ball ∧ Admitted c) (ballShare _ AllLive.Proof.Rate.sphere_eq _
    fun c hc => and_iff_right hc)).trans
    (event_le_add_excess _ ballLaw _)
  have b := a.trans (add_le_add_right excess_ballLaw _)
  rw [← mean_ind, ballLaw, mean_map', half_pow, ← tsub_le_iff_right, ← ENNReal.ofReal_sub _ (by positivity)] at b
  rw [← mean_ind]
  refine (ENNReal.ofReal_le_ofReal ?_).trans b
  have : (1 : ℝ) / 2 ^ 400 ≤ 1 / 2 ^ 20 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  norm_num at this ⊢; linarith

end MoulinTables.Witness
