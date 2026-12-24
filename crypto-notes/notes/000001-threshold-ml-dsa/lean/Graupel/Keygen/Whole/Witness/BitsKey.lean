import Graupel.Keygen.Whole.Proof.Laws.TailKey
import Graupel.Proof.StockRate
/-! # Key generation: the value of the key test passes its cap at most half of the time -/
noncomputable section
namespace Graupel.Keygen.Whole.BitRate
open Classical Finset Common
open Graupel.Proof.Sign.Stock hiding mean_add mean_const mean_congr mean_le mean_mul mean_sum mean Draw
open Graupel.Proof.Sign
open scoped ENNReal

/-- The value of the key test. -/
def keyValue (s : Pair) : ℤ := 171500 * (KeyTail.weighted s : ℤ) + sideSum (correlation 1 36 s s · ^ 2)
theorem mean_sides : Stock.mean S = 101190348800 / 9 := by
  have line : Stock.mean (fun ω => ∑ a, heavy a ^ 2 * cy a ω) = 0 := by
    rw [Stock.mean_sum]
    exact sum_eq_zero fun a _ => by rw [mean_smul, mean_cy, mul_zero]
  rw [Stock.mean_congr S_eq, Stock.mean_add, Stock.mean_add, Stock.mean_add, mean_smul, line, mean_C, mean_Q, Stock.mean_const,
    sum_heavy_fn fun h => h ^ 2]
  norm_num
theorem fails_key (ω : Stock.Draw Ix) (h : 82261899999 < keyValue (keyOf ω)) : 1363000 < X ω ∨ 67500000000 ≤ S ω := by
  have e : (82261899999 : ℝ) < 171500 * A 0 ω + S ω := by
    rw [← A_eq, ← sides_eq, KeyTail.zero_eq]; exact_mod_cast h
  rw [X_eq, mu_val]
  by_contra c
  simp only [not_or, not_lt, not_le, mid, tilt] at c
  linarith [c.1, c.2]
set_option linter.constructorNameAsVariable false in
/-- Cantelli's inequality on the linear form of the key test, and Markov's inequality on the sum of squares. -/
theorem either_le {E : Pair → Prop} (hE : ∀ ω, E (keyOf ω) → 1363000 < X ω ∨ 67500000000 ≤ S ω) :
    mean Common.Stock.key (fun s => ind (E s)) ≤ 1 / 2 := by
  have n := Stock.card_pos (ι := Ix)
  have one := cantelli (lam := 1363000) (by norm_num)
  have two := count_le (P := fun ω => 67500000000 ≤ S ω) (F := S) (t := 67500000000) (by norm_num) S_nonneg fun _ h => h
  rw [V_val] at one
  rw [mean_sides] at two
  have both : #{ω : Stock.Draw Ix | E (keyOf ω)} ≤
      #{ω : Stock.Draw Ix | 1363000 < X ω} + #{ω : Stock.Draw Ix | 67500000000 ≤ S ω} := by
    refine (card_le_card fun ω h => ?_).trans (card_union_le ..)
    simp only [mem_filter, mem_univ, true_and, mem_union] at h ⊢
    exact hE ω h
  refine (ENNReal.toReal_le_toReal (mean_ind_ne_top _ _) (by simp)).1 ?_
  rw [mean_ind, ← chance, chance_stock, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  refine (div_le_div_of_nonneg_right (Nat.cast_le.2 both) n.le).trans ?_
  rw [Nat.cast_add, add_div]
  exact (add_le_add one two).trans (by norm_num)
theorem key_fails : mean Common.Stock.key (fun s => ind (82261899999 < keyValue s)) ≤ 1 / 2 := either_le fails_key
end Graupel.Keygen.Whole.BitRate
