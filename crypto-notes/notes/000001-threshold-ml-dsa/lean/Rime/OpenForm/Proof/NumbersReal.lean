import Rime.OpenForm.Statement.Numbers
import Rime.Proof.Closed.Base
/-! # The estimates of Rime/Proof/Closed at the exponent of the open form -/
noncomputable section
set_option exponentiation.threshold 2100
namespace Rime.Tie.OpenTie.Outer.Num
open Classical Real Finset Function Shared.Games Shared.GamesRime Common Rime.Bound Rime.Keygen
open Rime.Model.Closed hiding ending_pow end_pow box_real
variable {Q : ℕ}
theorem power_mem : 0 ≤ power ∧ power ≤ 1 ∧ (9996 / 10000 : ℝ) ≤ power := by unfold power; norm_num
theorem exp_39 {x : ℝ} (h : x ≤ 3885 / 10000) : exp x ≤ 1477 / 1000 := by
  have e : exp x = exp (x / 64) ^ 64 := by rw [← exp_nat_mul]; congr 1; push_cast; ring
  rw [e]
  exact (pow_le_pow_left₀ (exp_pos _).le (exp_le (y := 3885 / 640000) (by linarith) (by norm_num) (by norm_num)) 64).trans (by norm_num)
theorem ending_pow {flip : ℕ} (f0 : 1000 ≤ flip) (f1 : flip ≤ 4000) {x U e : ℝ} (x0 : 0 ≤ x) (u0 : 0 ≤ U) (e0 : 0 ≤ e)
    (hu : U ^ power ≤ e + 1 / 2 ^ 299) (weak) :
    ((1 + 1 / 2 ^ 34) * Rime.Num.ending flip x U weak) ^ power ≤
      (1 + 1 / 2 ^ 17) * (x ^ power + (if weak then 1 else (flip : ℝ) / 1000) * e) + 3 / 2 ^ 218 := by
  obtain ⟨p0, p1, p2⟩ := power_mem
  have g0 : (1 : ℝ) ≤ flip / 1000 := by rw [le_div_iff₀ (by norm_num)]; exact_mod_cast (by omega : 1 * 1000 ≤ flip)
  have g1 : (flip : ℝ) / 1000 ≤ 4 := by rw [div_le_iff₀ (by norm_num)]; exact_mod_cast (by omega : flip ≤ 4 * 1000)
  have s₁ : (1 / 2 ^ 218 : ℝ) ^ power ≤ 1 / 2 ^ 217 := rpow_small 217 (by positivity) le_rfl (by norm_num; linarith)
  have s₂ : (1 / 2 ^ 309 : ℝ) ^ power ≤ 1 / 2 ^ 308 := rpow_small 308 (by positivity) le_rfl (by norm_num; linarith)
  have xp := rpow_nonneg x0 power
  have d0 : (0 : ℝ) ≤ 1 / 2 ^ 218 := by positivity
  have top {T t : ℝ} (T0 : 0 ≤ T) (ht : T ^ power ≤ t) : ((1 + 1 / 2 ^ 34) * ((1 + 1 / 2 ^ 19) * (x + 1 / 2 ^ 218 + T))) ^ power ≤
      (1 + 1 / 2 ^ 34) * ((1 + 1 / 2 ^ 19) * (x ^ power + 1 / 2 ^ 217 + t)) := by
    refine (pw (by norm_num) (by positivity) p0 p1).trans (mul_le_mul_of_nonneg_left ((pw (by norm_num) (by positivity) p0 p1).trans
      (mul_le_mul_of_nonneg_left ?_ (by norm_num))) (by norm_num))
    exact (sub (by positivity) T0 p0 p1).trans (add_le_add ((sub x0 d0 p0 p1).trans (add_le_add le_rfl s₁)) ht)
  cases weak
  · simp only [Rime.Num.ending, Bool.false_eq_true, if_false]
    generalize (flip : ℝ) / 1000 = g at *
    have gp : 0 ≤ g := by linarith
    have t : ((1 + 1 / 2 ^ 35) * (g * ((1 + 1 / 2 ^ 19) * U) + 1 / 2 ^ 309)) ^ power ≤
        (1 + 1 / 2 ^ 35) * (g * ((1 + 1 / 2 ^ 19) * (e + 1 / 2 ^ 299)) + 1 / 2 ^ 308) := by
      refine (pw (by norm_num) (by positivity) p0 p1).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      refine (sub (by positivity) (by positivity) p0 p1).trans (add_le_add ?_ s₂)
      exact (pw g0 (by positivity) p0 p1).trans (mul_le_mul_of_nonneg_left ((pw (by norm_num) u0 p0 p1).trans
        (mul_le_mul_of_nonneg_left hu (by norm_num))) gp)
    refine (top (by positivity) t).trans ?_
    have ge := mul_nonneg gp e0
    linarith
  · simp only [Rime.Num.ending, if_true]
    refine (top u0 hu).trans ?_
    linarith
theorem end_pow (S : Size Q) {v f} (L : Lin v f) {F : Core.Frame} {D} (h : f 2 (2 + 2 * (16 * ((F.tries + 1) * F.na) + 16)) ≤ Q)
    {e : ℝ} (he : selfTarget ((Core.toSis F).run D) ^ power ≤ e ∨
      forge (fun _ => unif _) (Rime.rename ((Core.toMu F).run D)) ^ power + eps Q ≤ e) : Core.endAdv F v D ^ power ≤ e := by
  obtain ⟨p0, p1, p2⟩ := power_mem
  have e0 := end_nonneg (D := D) S L h
  rcases he with he | he
  · exact (rpow_le_rpow e0 (min_le_left _ _) p0).trans he
  · refine (rpow_le_rpow e0 (min_le_right _ _) p0).trans (le_trans ?_ he)
    rw [(L.under _ _).factor]
    obtain ⟨ε0, ε1⟩ := S.eps
    have ε : 0 < eps Q := by linarith only [ε0]
    have a : (f 2 (2 + 2 * (16 * ((F.tries + 1) * F.na) + 16)) : ℝ) ≤ Q := by exact_mod_cast h
    have z := (pair' S h).1
    refine (sub ENNReal.toReal_nonneg z p0 p1).trans (add_le_add le_rfl ?_)
    have b : (f 2 (2 + 2 * (16 * ((F.tries + 1) * F.na) + 16)) : ℝ) * (f 2 (2 + 2 * (16 * ((F.tries + 1) * F.na) + 16)) - 1) / 2 /
        ((2 ^ 512 : ℕ) : ℝ) ≤ eps Q ^ (2 : ℝ) := by
      generalize f 2 _ = m at *
      have : (m : ℝ) * (m - 1) ≤ Q * Q := (mul_le_mul_of_nonneg_left (by linarith only [a] : (m : ℝ) - 1 ≤ Q) (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_right a (Nat.cast_nonneg _))
      have q0 : (0 : ℝ) ≤ Q * Q := by positivity
      rw [Nat.cast_pow, Nat.cast_ofNat, rpow_two]; unfold eps; rw [div_pow, sq]; linarith only [this, q0]
    refine (rpow_le_rpow z b p0).trans ?_
    rw [← rpow_mul ε.le]
    exact (rpow_le_rpow_of_exponent_ge ε ε1 (by linarith only [p2] : 1 ≤ 2 * power)).trans (le_of_eq (rpow_one _))
theorem box_real {P y X fr l L x e g α β : ℝ} (hP : 1 ≤ 1 / P) (X0 : 0 ≤ X) (fr0 : 0 ≤ fr) (fr1 : fr ≤ 1 / 2 ^ 300)
    (l0 : 0 ≤ l) (L0 : 0 ≤ L) (s : l + L ≤ 3885 / 10000) (x0 : 0 ≤ x) (ge : 0 ≤ g * e)
    (b1 : β ≤ 1) (b2 : 299 / 300 ≤ β) (hp : power = α * β) (hX : X ^ power ≤ (1 + 1 / 2 ^ 17) * (x + g * e) + 3 / 2 ^ 218)
    (hy : y ≤ 1 / P * (1 / 2 ^ 218 + exp l * ((√(exp L * X ^ α + fr) + 0) ^ 2) ^ β)) :
    y ≤ 1 / P * (148 / 100 * (x + g * e) + 1 / 2 ^ 215) := by
  have Xp := rpow_nonneg X0 α
  have Y0 : 0 ≤ exp L * X ^ α + fr := by positivity
  rw [add_zero, sq_sqrt Y0] at hy
  have b0 : (0 : ℝ) ≤ β := by linarith only [b2]
  have s₂ : fr ^ β ≤ 1 / 2 ^ 299 := rpow_small 299 fr0 fr1 (by push_cast; linarith only [b2])
  have a : (exp L * X ^ α + fr) ^ β ≤ exp L * X ^ power + 1 / 2 ^ 299 := by
    refine (sub (by positivity) fr0 b0 b1).trans (add_le_add ((pw (one_le_exp L0) Xp b0 b1).trans (le_of_eq ?_)) s₂)
    rw [← rpow_mul X0, hp]
  refine hy.trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hP))
  have b := mul_le_mul_of_nonneg_left a (exp_pos l).le
  have e₂ : exp l ≤ 1477 / 1000 := exp_39 (by linarith only [s, L0])
  have e₃ : exp l * exp L ≤ 1477 / 1000 := by rw [← exp_add]; exact exp_39 s
  have r : exp l * exp L * X ^ power ≤ 1477 / 1000 * ((1 + 1 / 2 ^ 17) * (x + g * e) + 3 / 2 ^ 218) :=
    mul_le_mul e₃ hX (rpow_nonneg X0 _) (by norm_num)
  have z : exp l * (exp L * X ^ power + 1 / 2 ^ 299) = exp l * exp L * X ^ power + exp l * (1 / 2 ^ 299) := by ring
  rw [z] at b; linarith only [b, e₂, r, x0, ge]
end Rime.Tie.OpenTie.Outer.Num
