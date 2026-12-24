import Ml87.Pingo.Rate.Proof.Base.Squares.Roots
import Ml87.Pingo.Rate.Statement.Shape
-- A copy of `Pingo.Squares.Proof.Shape`, cut to what is used here.
/-! # The table of cosines, and the first inequality of the key check -/
noncomputable section
namespace Pingo.Squares
open Finset Coin Relation Real Common.Negacyclic
open Glaze (Elt avg sd)
open Glaze.Proof

/-- The table of cosines errs by at most one unit for each coefficient but the constant one. -/
theorem atRoots_near (a : Fin 128 → ℤ) (k : Fin 128) {M : ℝ} (hM : 0 ≤ M) (h : ∀ t, t ≠ 0 → |(a t : ℝ)| ≤ M) :
    |atRoots a k - 2 ^ 120 * val (fun t => a t) k| ≤ 128 * M := by
  have c0 : cosine 0 = 2 ^ 120 := by
    rw [cosine, Nat.cast_zero, mul_zero, zero_div, cos_zero, mul_one, show (2 : ℝ) ^ 120 = ((2 ^ 120 : ℤ) : ℝ) by norm_num,
      round_intCast]
  have e : (atRoots a k : ℝ) - 2 ^ 120 * val (fun t => a t) k =
      ∑ t, if t = 0 then 0 else 2 * (a t * (cosine ((2 * k + 1) * t) - 2 ^ 120 * wave k t)) := by
    have : (2 : ℝ) ^ 120 * a 0 = ∑ t, if t = 0 then (2 : ℝ) ^ 120 * a t else 0 := by rw [sum_ite_eq', if_pos (mem_univ _)]
    rw [atRoots, Int.cast_sub, Int.cast_mul, Int.cast_mul, Int.cast_sum, Int.cast_pow, Int.cast_ofNat, this, val, mul_sum, mul_sum,
      ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun t _ => ?_
    rw [Int.cast_mul]
    split_ifs with ht
    · subst ht
      rw [Fin.val_zero, mul_zero, c0, wave, mul_zero, Nat.cast_zero, mul_zero, zero_div, cos_zero, Int.cast_pow, Int.cast_ofNat]
      ring
    · ring
  rw [e]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ M fun t _ => ?_).trans_eq (by simp))
  split_ifs with ht
  · rwa [abs_zero]
  · have h1 : |(cosine ((2 * k + 1) * t) : ℝ) - 2 ^ 120 * wave k t| ≤ 1 / 2 := by rw [abs_sub_comm]; exact abs_sub_round _
    have := mul_le_mul (h t ht) h1 (abs_nonneg _) hM
    rw [abs_mul, abs_mul, abs_two]
    exact (mul_le_mul_of_nonneg_left this zero_le_two).trans_eq (by ring)

theorem spread_iff {r : Row} {κ : Fin 128 → ℤ} :
    Spread r κ ↔ 60 * avg (squares κ) + 54.9 * sd (squares κ) ≤ r.Bt ^ 2 := by
  have self : conj (lift (whole κ)) = lift (whole κ) := by rw [lift_whole, conj_whole]
  have e : lift (spin (whole κ) (whole κ)) = mul (lift (whole κ)) (conj (lift (whole κ))) := by rw [self, lift_spin]
  have h0 : avg (squares κ) = lift (spin (whole κ) (whole κ)) 0 := by rw [e, gram_zero, avg_squares]
  have h1 : avg (fun j => (squares κ j - avg (squares κ)) ^ 2) =
      ∑ t, lift (spin (whole κ) (whole κ)) t ^ 2 - lift (spin (whole κ) (whole κ)) 0 ^ 2 := by
    have := avg_gram (lift (whole κ)) (avg (squares κ))
    simp only [squares_eq] at this
    rw [this, ← avg_squares, ← e, ← h0]; ring
  have h2 : 0 ≤ sd (squares κ) := Real.sqrt_nonneg _
  have h3 : sd (squares κ) ^ 2 = ∑ t, lift (spin (whole κ) (whole κ)) t ^ 2 - lift (spin (whole κ) (whole κ)) 0 ^ 2 := by
    rw [← h1]; exact Real.sq_sqrt (avg_nonneg fun _ => sq_nonneg _)
  have h4 : Spread r κ ↔ (0 : ℝ) ≤ r.Bt ^ 2 - 60 * avg (squares κ) ∧
      (5490 * sd (squares κ)) ^ 2 ≤ (100 * (r.Bt ^ 2 - 60 * avg (squares κ))) ^ 2 := by
    rw [mul_pow, h3, h0]; simp only [Spread, lift]; norm_cast
  rw [h4]
  refine ⟨fun h => ?_, fun h => ⟨by linarith, pow_le_pow_left₀ (by positivity) (by linarith) 2⟩⟩
  have := (abs_le_of_sq_le_sq' h.2 (by linarith [h.1])).2
  linarith

theorem first_of_spread {r : Row} {κ : Fin 128 → ℤ} (h : Spread r κ) :
    60 * avg (squares κ) + 54.9 * sd (squares κ) ≤ r.Bt ^ 2 := spread_iff.1 h


end Pingo.Squares
